module

public import Whitefoot.ConcurrencyLemmas

/-! # Origins of bindings reached by a step

A reference selects only bindings whose origins prefix the origin holding
the reference. This is a property of the pre-row store. In particular a
new reference cannot justify its own selection. At a join we also account
for the children's copies and the destinations of context results.
-/

@[expose] public section


namespace Kernel.Lineage

variable {P : Type} {o x y z : StrandId} {ids : List StrandId} {N : StrandId → Prop}
  {m n u : Machine P} {s t : Store} {p : Place} {a : ActId}

theorem chain (h : x <+: y) (k : y <+: z) : x <+: z := by
  obtain ⟨l, rfl⟩ := h
  obtain ⟨r, rfl⟩ := k
  exact ⟨l ++ r, (List.append_assoc ..).symm⟩

def Local (o : StrandId) (p : Place) : Prop :=
  ∀ a name, p.root = .binding a name → a.1 <+: o

theorem Local.extend (h : Local x p) (sub : x <+: y) : Local y p :=
  fun a name eq => chain (h a name eq) sub

theorem Local.under {q : Place} (h : Local x p) (covers : p.covers q = true) : Local x q := by
  simp only [Place.covers, Bool.and_eq_true, beq_iff_eq] at covers
  have eq := covers.1
  exact fun a name e => h a name (eq.symm.trans e)

theorem Local.copy (o : StrandId) (i : Nat) : Local o (copyPlace (o, 0) i) := by
  intro a name eq
  cases eq
  exact ⟨[], by simp⟩

theorem Local.copyOf (o : StrandId) (x : CellPart) : Local o (x.copy (o, 0)) :=
  Local.copy o x.index

/-- The places a cell stands for have the root of the place it names. -/
theorem Local.part {c : CellPlaces} {q : Place} {sub : Path} (h : Local o c.toPlace) (part : c.Part q sub) :
    Local o q := by
  intro a name eq
  exact h a name (part.root.symm.trans eq)

def Redirects (o : StrandId) (r : List (CellPlaces × Place)) : Prop :=
  ∀ d ∈ r, Local o d.2

theorem Redirects.extend {r : List (CellPlaces × Place)} (h : Redirects x r)
    (sub : x <+: y) : Redirects y r :=
  fun d mem => (h d mem).extend sub

theorem Local.redirect {r : List (CellPlaces × Place)} (h : Local o p)
    (safe : Redirects o r) : Local o (p.redirectBy r) := by
  unfold Place.redirectBy
  split
  · rename_i c q eq
    exact safe (c, q) (List.mem_of_find?_eq_some eq)
  · exact h

/-- The condition on an individual store entry. Only bindings can hold
references, including range bases and every element of a range. -/
def Entry (r : Root) (v : Held) : Prop :=
  ∀ q ∈ v.places, ∃ a name, r = .binding a name ∧ Local a.1 q

def Roots (s : Store) : Prop :=
  ∀ d ∈ s.roots, Entry d.1 d.2

theorem Entry.owned (r : Root) (v : Owned) : Entry r (.owned v) := by
  simp [Entry, Held.places, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors]

theorem Entry.value {v : Held} (r : Root) (h : v.targets = none) : Entry r v := by
  cases v with
  | owned w => exact .owned r w
  | _ => contradiction

theorem Entry.binding {v : Held} {a : ActId} {name : String}
    (h : ∀ q ∈ v.places, Local a.1 q) : Entry (.binding a name) v :=
  fun q mem => ⟨a, name, rfl, h q mem⟩

theorem Roots.lookup {r : Root} {v : Held} (h : Roots s) (eq : s.root? r = some v) :
    Entry r v := by
  unfold Store.root? at eq
  cases e : s.roots.find? (·.1 == r) with
  | none => simp [e] at eq
  | some d =>
    have found := List.find?_some e
    have same : d.1 = r := beq_iff_eq.mp found
    simp [e] at eq
    rw [← same, ← eq]
    exact h d (List.mem_of_find?_eq_some e)

theorem Roots.localTo {r : List (CellPlaces × Place)} (h : Roots s) (safe : Redirects a.1 r)
    (loc : LocalTo [s] a r p) : Local a.1 p := by
  intro b name ep
  rcases loc b name ep with rfl | ⟨d, mem, cov⟩ | ⟨u, hu, k, v, hv, q, hq, cov⟩
  · exact ⟨[], by simp⟩
  · exact ((safe d mem).under cov) b name ep
  · obtain rfl := List.mem_singleton.mp hu
    obtain ⟨act, nm, same, ok⟩ := h.lookup hv q hq
    cases same
    exact (ok.under cov) b name ep

theorem Roots.set {r : Root} {w : Option Held} (h : Roots s)
    (ok : ∀ v, w = some v → Entry r v) : Roots (s.setRoot r w) := by
  intro d mem
  cases w with
  | none => exact h d (List.mem_filter.mp mem).1
  | some v =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ok v rfl
    · exact h d (List.mem_filter.mp tail).1

theorem Roots.put {w : Option Held} (h : Roots s) (eq : s.put p w = some t)
    (ok : ∀ v, w = some v → Entry p.root v) : Roots t ∧ t.acts = s.acts := by
  unfold Store.put at eq
  split at eq
  · cases eq
    exact ⟨h.set ok, by cases w <;> rfl⟩
  · split at eq
    · simp only [Option.map_eq_some_iff] at eq
      obtain ⟨v, _, rfl⟩ := eq
      exact ⟨h.set (by intro w e; cases e; exact .owned _ _), rfl⟩
    · simp only [Option.map_eq_some_iff] at eq
      obtain ⟨v, _, rfl⟩ := eq
      exact ⟨h.set (by intro w e; cases e; exact .owned _ _), rfl⟩
    · contradiction

def Args (o : StrandId) (args : List (String × Held)) : Prop :=
  ∀ d ∈ args, ∀ p ∈ d.2.places, Local o p

theorem Args.extend {args : List (String × Held)} (h : Args x args)
    (sub : x <+: y) : Args y args :=
  fun d hd p hp => (h d hd p hp).extend sub

theorem bind {args : List (String × Held)} (h : Roots s) (ok : Args a.1 args) :
    Roots (bindArgs s a args) ∧ (bindArgs s a args).acts = a :: s.acts := by
  suffices ∀ (l : List (String × Held)) (u : Store), Args a.1 l → Roots u →
      let v := l.foldl (fun t d => t.setRoot (.binding a d.1) (some d.2)) u
      Roots v ∧ v.acts = u.acts from this args (s.beginActivation a) ok h
  intro l
  induction l with
  | nil => exact fun u _ hu => ⟨hu, rfl⟩
  | cons d ds ih =>
    intro u safe hu
    exact ih (u.setRoot (.binding a d.1) (some d.2))
      (fun b hb => safe b (List.mem_cons_of_mem _ hb))
      (hu.set (by intro v e; cases e; exact .binding (safe d List.mem_cons_self)))

theorem Roots.drop (h : Roots s) (a : ActId) : Roots (s.dropActivation a) :=
  fun d mem => h d (List.mem_filter.mp mem).1

/-- A join may also read a copy or deliver a result on behalf of a child. -/
def Allowed (o : StrandId) (ids : List StrandId) (p : Place) : Prop :=
  Local o p ∨ ∃ i ∈ ids, Local i p

/-- What an event of a step names, where the step runs in origin `o` and joins
the strands `ids`: an access names a place it may read or write; a reference,
a binding of an activation of `o` or of a child of it of which `N` holds, and
places that activation may name (`Local`); the end of a scope, bindings of activations of `o` or of the strands joined; a
start, a child of `o` of which `N` holds; and a join, a strand of `ids`. -/
def Kind (N : StrandId → Prop) (o : StrandId) (ids : List StrandId) : EvKind → Prop
  | .access acc => Allowed o ids acc.place
  | .refBind r ts b => ∀ (a : ActId) (name : String), r = .binding a name →
      (a.1 = o ∨ (∃ i, a.1 = o ++ [i]) ∧ N a.1) ∧ ∀ p ∈ ts ++ b.places, Local a.1 p
  | .scopeEnd rs => ∀ r ∈ rs, ∃ (a : ActId) (name : String), r = .binding a name ∧ (a.1 = o ∨ a.1 ∈ ids)
  | .start x => (∃ i, x = o ++ [i]) ∧ N x
  | .join x => x ∈ ids
  | _ => True

/-- Every child. -/
def Any : StrandId → Prop := fun _ => True

/-- Event `e` puts a reference in a binding of an activation of an origin above
`o`, which an access among the events `es` writes: a member hands a reference
to a variable of the statement around it. Its targets and support are local
to the receiving origin, as for the other bindings in `Kind`. -/
def Handed (o : StrandId) (es : List Event) (e : Event) : Prop :=
  ∃ (a : ActId) (name : String) (ts : List Place) (b : RefSupport),
    e.kind = .refBind (.binding a name) ts b ∧ a.1 <+: o ∧
      (∀ p ∈ ts ++ b.places, Local a.1 p) ∧ ∃ d ∈ es, ∃ acc, d.kind = .access acc ∧ acc.place.root = .binding a name

theorem Handed.mono {es fs : List Event} {e : Event} (h : Handed o es e) (sub : ∀ d ∈ es, d ∈ fs) :
    Handed o fs e := by
  obtain ⟨a, name, ts, b, kind, pre, targets, d, mem, acc⟩ := h
  exact ⟨a, name, ts, b, kind, pre, targets, d, sub d mem, acc⟩

def Trace (N : StrandId → Prop) (o : StrandId) (ids : List StrandId) (m n : Machine P) : Prop :=
  ∃ es, n.trace.toList = m.trace.toList ++ es ∧ ∀ e ∈ es, Kind N o ids e.kind ∨ Handed o es e

theorem Trace.same (eq : n.trace = m.trace) : Trace N o ids m n :=
  ⟨[], by simp [eq], by simp⟩

theorem Trace.trans (h : Trace N o ids m n) (k : Trace N o ids n u) : Trace N o ids m u := by
  obtain ⟨es, he, le⟩ := h
  obtain ⟨fs, hf, lf⟩ := k
  refine ⟨es ++ fs, by rw [hf, he, List.append_assoc], ?_⟩
  intro e mem
  exact (List.mem_append.mp mem).elim
    (fun h => (le e h).imp id fun h => h.mono fun _ => List.mem_append_left _)
    (fun h => (lf e h).imp id fun h => h.mono fun _ => List.mem_append_right _)

theorem Trace.events (h : Trace N o ids m n) {e : Event} (mem : e ∈ stepEvents m n) :
    Kind N o ids e.kind ∨ Handed o (stepEvents m n) e := by
  obtain ⟨es, eq, ok⟩ := h
  have same : stepEvents m n = es := by
    unfold stepEvents
    rw [eq, ← Array.length_toList (xs := m.trace), List.drop_left]
  rw [same] at mem ⊢
  exact ok e mem

/-- An event that puts a reference nowhere is of its kind. -/
theorem Trace.kind (h : Trace N o ids m n) {e : Event} (mem : e ∈ stepEvents m n)
    (plain : ∀ r ts b, e.kind ≠ .refBind r ts b) : Kind N o ids e.kind :=
  (h.events mem).elim id fun ⟨_, _, _, _, kind, _⟩ => absurd kind (plain _ _ _)

/-- The non-structural part of a step, before updating the strand or
allocating or dropping activations. -/
structure Quiet (N : StrandId → Prop) (o : StrandId) (ids : List StrandId) (m n : Machine P) : Prop where
  strands : n.strands = m.strands
  origins : n.origins = m.origins
  members : n.members = m.members
  store : Roots m.store → Roots n.store ∧ n.store.acts = m.store.acts
  trace : Trace N o ids m n

theorem Quiet.refl (m : Machine P) : Quiet N o ids m m :=
  ⟨rfl, rfl, rfl, fun h => ⟨h, rfl⟩, .same rfl⟩

theorem Quiet.noteLaunch (m : Machine P) (x : StrandId) (site : Nat) (pt : P) :
    Quiet N o ids m (m.noteLaunch x site pt) :=
  ⟨rfl, rfl, rfl, fun h => ⟨h, rfl⟩, .same rfl⟩

theorem Quiet.trans (h : Quiet N o ids m n) (k : Quiet N o ids n u) : Quiet N o ids m u :=
  ⟨k.strands.trans h.strands, k.origins.trans h.origins, k.members.trans h.members,
   fun r => ⟨(k.store (h.store r).1).1, (k.store (h.store r).1).2.trans (h.store r).2⟩,
   h.trace.trans k.trace⟩

theorem Quiet.emit (m : Machine P) (s : StrandId) (ks : List EvKind)
    (ok : ∀ k ∈ ks, Kind N o ids k) : Quiet N o ids m (m.emit s ks) := by
  unfold Machine.emit
  split
  · refine ⟨rfl, rfl, rfl, fun h => ⟨h, rfl⟩,
      ⟨ks.map (fun k => (⟨s, k, m.originOf s, false⟩ : Event)), ?_, ?_⟩⟩
    · simp only [Array.toList_append]
    · intro e mem
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
      exact .inl (ok k hk)
  · exact ⟨rfl, rfl, rfl, fun h => ⟨h, rfl⟩, .same rfl⟩

/-- As `Quiet.emit`, for events among which an access writes each binding of an
origin above that takes a reference. -/
theorem Quiet.emitRow (m : Machine P) (s : StrandId) (ks : List EvKind)
    (ok : ∀ k ∈ ks, Kind N o ids k ∨ ∃ (a : ActId) (name : String) (ts : List Place) (b : RefSupport),
      k = .refBind (.binding a name) ts b ∧ a.1 <+: o ∧ (∀ p ∈ ts ++ b.places, Local a.1 p) ∧
        ∃ acc, EvKind.access acc ∈ ks ∧ acc.place.root = .binding a name) :
    Quiet N o ids m (m.emit s ks) := by
  unfold Machine.emit
  split
  · refine ⟨rfl, rfl, rfl, fun h => ⟨h, rfl⟩,
      ⟨ks.map (fun k => (⟨s, k, m.originOf s, false⟩ : Event)), ?_, ?_⟩⟩
    · simp only [Array.toList_append]
    · intro e mem
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
      refine (ok k hk).imp id ?_
      rintro ⟨a, name, ts, b, eq, pre, targets, acc, there, root⟩
      exact ⟨a, name, ts, b, eq, pre, targets, _, List.mem_map.mpr ⟨_, there, rfl⟩, acc, rfl, root⟩
  · exact ⟨rfl, rfl, rfl, fun h => ⟨h, rfl⟩, .same rfl⟩

theorem Quiet.mark (h : Quiet N o ids m n) : Quiet N o ids m (n.markHost m.trace.size) := by
  obtain ⟨es, trace, localEvents⟩ := h.trace
  refine ⟨h.strands, h.origins, h.members, h.store, ⟨_, Machine.markHost_append trace, ?_⟩⟩
  intro e he
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
  refine (localEvents v hv).imp id ?_
  rintro ⟨a, name, ts, b, kind, pre, targets, d, mem, acc, access, root⟩
  exact ⟨a, name, ts, b, kind, pre, targets, _, List.mem_map.mpr ⟨d, mem, rfl⟩, acc, access, root⟩

theorem Quiet.claims (m : Machine P) (as : List Access) :
    Quiet N o ids m (m.noteClaims as) := by
  unfold Machine.noteClaims
  induction as generalizing m with
  | nil => exact .refl _
  | cons a as ih =>
    rw [List.foldl_cons]
    refine Quiet.trans ?_ (ih _)
    split
    · split
      · exact ⟨rfl, rfl, rfl, fun h => ⟨h, rfl⟩, .same rfl⟩
      · exact .refl _
    · exact .refl _

theorem Quiet.lookup (h : Quiet N o ids m n) (s : StrandId) : n.strand? s = m.strand? s := by
  simp only [Machine.strand?, h.strands]

theorem Quiet.count (h : Quiet N o ids m n) (s : StrandId) : n.counts s = m.counts s := by
  simp only [Machine.counts, h.origins]

private theorem writeEntry {s₀ : Store} {v : Held} {acc : Access} {evs : List RowEvent}
    (valid : evs.all (RowEvent.validOrigin s₀ a) = true) (roots : Roots s₀)
    (places : ∀ q ∈ RowEvent.places evs, Local a.1 q)
    (whole : p.path = []) (mem : ∀ e ∈ RowEvent.ofWrite acc p v, e ∈ evs) :
    Entry p.root v := by
  cases ht : v.targets with
  | none => exact .value _ ht
  | some ts =>
    have bind := mem (.refBind p.root ts v.support) (by simp [RowEvent.ofWrite, whole, ht])
    have origin := List.all_eq_true.mp valid _ bind
    cases r : p.root with
    | binding b name =>
      rw [r] at origin
      apply Entry.binding
      intro q hq
      have named : q ∈ ts ++ v.support.places := by simpa [Held.places, ht] using hq
      rcases RowEvent.validOrigin_bind origin with rfl | all
      · exact places q (List.mem_flatMap.mpr ⟨_, bind, named⟩)
      · exact roots.localTo (r := []) (fun _ he => nomatch he) (all q named)
    | _ => simp [RowEvent.validOrigin, r] at origin

/-- An access of the row writes each binding the row puts a reference in. -/
theorem rowBinds {r : StrandReach} {row : Row P} {evs : List RowEvent} {ctl : Control P} {acc : List RowEvent}
    (run : execRow r row s acc = .ok t evs ctl)
    (before : ∀ x ts b, RowEvent.refBind x ts b ∈ acc → ∃ d v, RowEvent.access d v ∈ acc ∧ d.place.root = x) :
    ∀ x ts b, RowEvent.refBind x ts b ∈ evs → ∃ d v, RowEvent.access d v ∈ evs ∧ d.place.root = x := by
  have more : ∀ {l : List RowEvent} {d : Access} {v : Option Held},
      (∀ x ts b, RowEvent.refBind x ts b ∈ l → ∃ d v, RowEvent.access d v ∈ l ∧ d.place.root = x) →
      ∀ x ts b, RowEvent.refBind x ts b ∈ l ++ [.access d v] →
        ∃ d' v', RowEvent.access d' v' ∈ l ++ [.access d v] ∧ d'.place.root = x := by
    intro l d v old x ts b mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨d', v', there, root⟩ := old x ts b h
      exact ⟨d', v', List.mem_append_left _ there, root⟩
    · cases List.mem_singleton.mp h
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at run
    split at run
    · exact ih _ run (more before)
    · cases run
  | consume p k mark ih =>
    simp only [execRow] at run
    split at run
    · exact ih _ run (more before)
    · cases run
  | write p v next ih =>
    simp only [execRow] at run
    split at run
    · refine ih run ?_
      intro x ts b mem
      rcases List.mem_append.mp mem with h | h
      · obtain ⟨d', v', there, root⟩ := before x ts b h
        exact ⟨d', v', List.mem_append_left _ there, root⟩
      · refine ⟨{ kind := .write, place := p.redirectBy r.redirect }, none, List.mem_append_right _ ?_, ?_⟩
        · unfold RowEvent.ofWrite
          split <;> exact List.mem_cons_self
        · unfold RowEvent.ofWrite at h
          split at h
          · rcases List.mem_cons.mp h with e | e
            · cases e
            · cases List.mem_singleton.mp e
              rfl
          · cases List.mem_singleton.mp h
    · cases run
  | claim p update k ih =>
    simp only [execRow] at run
    split at run
    · split at run
      · exact ih _ run (more before)
      · split at run
        · exact ih _ run (more before)
        · cases run
    · cases run
  | outside => cases run
  | finish =>
    simp only [execRow, RowResult.ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact before

private theorem rowStore {s₀ : Store} {r : StrandReach} {row : Row P} {evs : List RowEvent}
    {ctl : Control P} {acc : List RowEvent}
    (valid : evs.all (RowEvent.validOrigin s₀ a) = true) (roots : Roots s₀)
    (places : ∀ q ∈ RowEvent.places evs, Local a.1 q)
    (run : execRow r row s acc = .ok t evs ctl) :
    (∀ e ∈ acc, e ∈ evs) ∧ (Roots s → Roots t ∧ t.acts = s.acts) := by
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at run
    split at run
    · obtain ⟨mem, post⟩ := ih _ run
      exact ⟨fun e he => mem e (List.mem_append_left _ he), post⟩
    · cases run
  | consume p k mark ih =>
    simp only [execRow] at run
    split at run
    · rename_i v u _ _ hp
      obtain ⟨mem, post⟩ := ih v run
      refine ⟨fun e he => mem e (List.mem_append_left _ he), fun h => ?_⟩
      obtain ⟨root, acts⟩ := h.put hp (by simp)
      exact ⟨(post root).1, (post root).2.trans acts⟩
    · cases run
  | write p v next ih =>
    simp only [execRow] at run
    split at run
    · rename_i u _ hp
      obtain ⟨mem, post⟩ := ih run
      refine ⟨fun e he => mem e (List.mem_append_left _ he), fun h => ?_⟩
      have ok : Entry (p.redirectBy r.redirect).root v := by
        cases path : (p.redirectBy r.redirect).path with
        | nil => exact writeEntry valid roots places path (fun e he => mem e (List.mem_append_right _ he))
        | cons =>
          cases v with
          | owned => exact .owned _ _
          | _ => simp [Store.put, path] at hp
      obtain ⟨root, acts⟩ := h.put hp (by intro w e; cases e; exact ok)
      exact ⟨(post root).1, (post root).2.trans acts⟩
    · cases run
  | claim p update k ih =>
    simp only [execRow] at run
    split at run
    · rename_i old _ _
      split at run
      · obtain ⟨mem, post⟩ := ih old run
        exact ⟨fun e he => mem e (List.mem_append_left _ he), post⟩
      · rename_i new _
        split at run
        · rename_i u hp
          obtain ⟨mem, post⟩ := ih old run
          refine ⟨fun e he => mem e (List.mem_append_left _ he), fun h => ?_⟩
          have v := List.all_eq_true.mp valid _ (mem _ (List.mem_append_right _ List.mem_cons_self))
          have ok : Entry (p.redirectBy r.redirect).root new := by
            cases new with
            | owned => exact .owned _ _
            | _ => simp [RowEvent.validOrigin] at v
          obtain ⟨root, acts⟩ := h.put hp (by intro w e; cases e; exact ok)
          exact ⟨(post root).1, (post root).2.trans acts⟩
        · cases run
    · cases run
  | outside => cases run
  | finish =>
    simp only [execRow, RowResult.ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨fun _ h => h, fun h => ⟨h, rfl⟩⟩

/-- The local facts used by the control after the row has run. -/
structure Operands (env : Env) (m : Machine P) (o : StrandId) (ctl : Control P) : Prop where
  value : ctl.receivesValue env m o = true
  places : ∀ p ∈ ctl.places, Local o p
  args : ∀ v ∈ ctl.passes, ∀ p ∈ v.places, Local o p

/-- The pre-row invariant applies once to the source binding and again
to its exact value, even when the binding and target have different owners. -/
theorem Roots.passed {r : List (CellPlaces × Place)} {reads : List Access} {v : Held}
    (roots : Roots s) (safe : Redirects a.1 r)
    (sources : ∀ q ∈ v.sources s reads, LocalTo [s] a r q)
    (hp : p ∈ v.places) : Local a.1 p := by
  unfold Held.sources at sources
  cases hx : reads.find? (forwardsRead s reads v) with
  | none =>
    rw [hx] at sources
    exact roots.localTo safe (sources p hp)
  | some x =>
    rw [hx] at sources
    have read := List.find?_some hx
    unfold forwardsRead at read
    have eq : s.root? x.place.root = some v :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp read).2
    obtain ⟨b, n, atRoot, under⟩ := roots.lookup eq p hp
    have fromBinding := roots.localTo safe (sources x.place List.mem_cons_self)
    exact under.extend (fromBinding b n atRoot)

theorem rowQuiet (stamp : WindowStamp) {env : Env} {st : Strand P} {f : Frame P} {evs : List RowEvent}
    {ctl : Control P} {row : Row P}
    (roots : Roots m.store) (frame : f.act.1 = f.origin)
    (safe : Redirects f.origin st.reach.redirect)
    (run : execRow st.reach row m.store [] = .ok t evs ctl)
    (src : RowSources env m st f evs ctl) :
    Operands env m f.origin ctl ∧
    Quiet N f.origin [] m ((({ m with store := t } : Machine P).emit st.id
      (stamp.kinds evs)).noteClaims (RowEvent.accesses evs)) := by
  obtain ⟨value, valid, _, _, localAt⟩ := src
  rw [← frame] at safe
  have atEvents : ∀ p ∈ RowEvent.places evs, Local f.act.1 p :=
    fun p hp => roots.localTo safe (localAt p (by simp [hp]))
  constructor
  · refine ⟨value, ?_, ?_⟩
    · intro p hp
      rw [← frame]
      exact roots.localTo safe (localAt p (by simp [hp]))
    · intro v hv p hp
      rw [← frame]
      exact roots.passed (a := f.act) (reads := ctl.argumentReads m f evs) (v := v) safe
        (fun q hq => localAt q (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, hq⟩))) hp
  · have first : Quiet N f.origin [] m { m with store := t } :=
      ⟨rfl, rfl, rfl, (rowStore valid roots atEvents run).2, .same rfl⟩
    refine first.trans ((Quiet.emitRow _ _ _ ?_).trans (Quiet.claims _ _))
    intro k hk
    rcases List.mem_append.mp hk with prev | window
    case inr =>
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp window
      exact Or.inl trivial
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp prev
    cases e with
    | refBind r ts b =>
      have origin := List.all_eq_true.mp valid _ he
      obtain ⟨a, name, rfl⟩ : ∃ a name, r = .binding a name := by
        cases r <;> first | exact ⟨_, _, rfl⟩ | simp [RowEvent.validOrigin] at origin
      right
      obtain ⟨d, v, there, root⟩ := rowBinds run (fun _ _ _ h => nomatch h) _ _ _ he
      refine ⟨a, name, ts, b, rfl, ?_, ?_, stamp.access d, List.mem_append_left _ (List.mem_map.mpr ⟨_, there, rfl⟩), root⟩
      · rw [← frame]
        exact atEvents _ (List.mem_flatMap.mpr ⟨_, there, List.mem_cons_self⟩) a name root
      · intro p hp
        rcases RowEvent.validOrigin_bind origin with rfl | all
        · exact atEvents p (List.mem_flatMap.mpr ⟨_, he, hp⟩)
        · exact roots.localTo (r := []) (fun _ hx => nomatch hx) (all p hp)
    | access a v =>
      left
      left
      rw [← frame]
      exact atEvents _ (List.mem_flatMap.mpr ⟨_, he, List.mem_cons_self⟩)

/-- A delayed tail drop belongs to the running origin and cannot
remove an activation of any frame still on the strand's stack. -/
def Owed (o : StrandId) (stack : List ActId) : Pending → Prop
  | .release p _ => Local o p
  | .endOfLife _ dest => ∀ p, dest = some p → Local o p
  | .drop act => act.1 = o ∧ act ∉ stack

def Queue (o : StrandId) (stack : List ActId) (ps : List Pending) : Prop :=
  ∀ p ∈ ps, Owed o stack p

def Result (id : StrandId) (st : Strand P) : Prop :=
  (∀ d, st.resultTo = some d → Local id d) ∧
  (∀ v, st.result = some v → v.targets = none)

end Kernel.Lineage
