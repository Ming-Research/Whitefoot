module

public import Whitefoot.RowReachRun
public import Whitefoot.RowPlaceParts
public import Whitefoot.ConcurrencyProof.SettledRows

/-!
# From the places of a row to what the locality premise asks of it

`RowReach` gives the places a row names for a set of places. Here the set is
what the frame may name (`Fit`): a place local to the frame that is no word.
`Grounds` lists what the machine before the row has to supply: what the
references in the frame's own bindings name, and, for a reference the row takes
from a binding of another activation, that the frame's own binding of that name
holds the same one. From these, `row_sources` derives `RowSources` of a row and
`test_sources` the two facts of a guard's test.

A handle that a control uses is read by the row itself. A frozen value is
reached through a reference the row took, and `keeps` says that a route keeps
it, or by a field step from a handle the row read, and `sourced` names where
that handle was.
-/

@[expose] public section


namespace Kernel.RowPlaces

open RowReaches

variable {P : Type} {u : Machine P} {st : Strand P} {f : Frame P} {home : String → Prop} {took : Place → Prop}
  {p q : Place}

/-- A place that a row of frame `f` names: one local to the frame, under a name
whose binding of the frame's activation it stands for (`home`), and in no
word. -/
structure Fit (u : Machine P) (f : Frame P) (home : String → Prop) (p : Place) : Prop where
  near : LocalTo [u.store] f.act [] p
  own : ∀ n, p.root = .binding f.act n → home n
  noWord : ∀ o, p.root ≠ .word o

theorem Fit.less (h : Fit u f home p) (over : p.covers q = true) : Fit u f home q := by
  have root := (ov_covers_iff.mp over).1
  refine ⟨fun a n eq => ?_, fun n eq => h.own n (root.symm.trans eq), fun o eq => h.noWord o (root.symm.trans eq)⟩
  rcases h.near a n (root.symm.trans eq) with own | ⟨_, no, _⟩ | ⟨s, hs, name, v, found, t, ht, cov⟩
  · exact .inl own
  · cases no
  · exact .inr (.inr ⟨s, hs, name, v, found, t, ht, ov_covers_trans cov over⟩)

/-- What the machine before a row of frame `f` supplies. `took` are the places
the row reads or consumes. -/
structure Grounds (u : Machine P) (f : Frame P) (home : String → Prop) (took : Place → Prop) : Prop where
  plain : ∀ r h, u.store.root? r = some h → h.places ≠ [] → ∃ a n, r = .binding a n
  home : ∀ n h, u.store.root? (.binding f.act n) = some h → ∀ q ∈ h.places, ∀ k, q.root = .binding f.act k → home k
  noWord : ∀ r h, u.store.root? r = some h → ∀ q ∈ h.places, ∀ o, q.root ≠ .word o
  /-- A reference taken from a binding of another activation is the one the
  frame's own binding of that name holds. -/
  outer : ∀ a n h, took ⟨.binding a n, []⟩ → a ≠ f.act → u.store.root? (.binding a n) = some h → h.places ≠ [] →
    u.store.root? (.binding f.act n) = some h

/-- What a whole binding holds that the row takes names places that fit. -/
theorem Grounds.values (g : Grounds u f home took) {h : Held} (path : p.path = [])
    (taken : took p) (found : u.store.root? p.root = some h) : Within (Fit u f home) h := by
  intro q hq
  have ne : h.places ≠ [] := fun none_ => by rw [none_] at hq; cases hq
  obtain ⟨a, n, root⟩ := g.plain _ _ found ne
  have whole : took ⟨.binding a n, []⟩ := by
    have same : (⟨.binding a n, []⟩ : Place) = p := congr (congrArg Place.mk root.symm) path.symm
    rw [same]
    exact taken
  have mine : u.store.root? (.binding f.act n) = some h := by
    by_cases eq : a = f.act
    · rw [← eq, ← root]
      exact found
    · exact g.outer a n h whole eq (by rw [← root]; exact found) ne
  exact ⟨fun b k _ => .inr (.inr ⟨u.store, List.mem_singleton.mpr rfl, n, h, mine, q, hq, ov_covers_refl q⟩),
    fun k eq => g.home n h mine q hq k eq, g.noWord _ h mine q hq⟩

/-- The handle a place the row read held before the row. -/
def ReadHandle (u : Machine P) (T : Place → Prop) (reads : List Access) (o : ObjId) : Prop :=
  ∃ p, T p ∧ ReadIn reads p ∧ u.store.get? p = some (.owned (.handle o)) ∧
    ∀ t, p.root = .state t → t ∈ st.reach.holding

/-- Each access a row records was one the machine admits. -/
theorem execRow_admitted {Q : Type} {r : StrandReach} {row : Row Q} : ∀ {s t : Store} {acc evs : List RowEvent}
    {ctl : Control Q}, execRow r row s acc = .ok t evs ctl →
      ∀ a ∈ RowEvent.accesses evs, a ∈ RowEvent.accesses acc ∨ (a.kind = .read → a.admitted r.holding = true) := by
  have split_ : ∀ {xs ys : List RowEvent} {a : Access}, a ∈ RowEvent.accesses (xs ++ ys) →
      a ∈ RowEvent.accesses xs ∨ a ∈ RowEvent.accesses ys := by
    intro xs ys a mem
    unfold RowEvent.accesses at mem ⊢
    rw [List.filterMap_append] at mem
    exact List.mem_append.mp mem
  have write_ : ∀ {a b : Access} {p : Place} {v : Held}, b.kind ≠ .read → a ∈ RowEvent.accesses (RowEvent.ofWrite b p v) →
      a.kind = .read → a.admitted r.holding = true := by
    intro a b p v kind mem is
    unfold RowEvent.ofWrite at mem
    split at mem <;> simp [RowEvent.accesses] at mem
    all_goals
      subst mem
      exact absurd is kind
  induction row with
  | read p k ih =>
    intro s t acc evs ctl ran a mem
    simp only [execRow] at ran
    split at ran
    · rename_i defined _
      rcases ih _ ran a mem with old | new
      · rcases split_ old with old | one
        · exact .inl old
        · simp [RowEvent.accesses] at one
          subst one
          exact .inr fun _ => (Bool.and_eq_true_iff.mp defined).2
      · exact .inr new
    · cases ran
  | consume p k mark ih =>
    intro s t acc evs ctl ran a mem
    simp only [execRow] at ran
    split at ran
    · rcases ih _ ran a mem with old | new
      · rcases split_ old with old | one
        · exact .inl old
        · simp [RowEvent.accesses] at one
          subst one
          exact .inr fun is => by cases is
      · exact .inr new
    · cases ran
  | write p v n ih =>
    intro s t acc evs ctl ran a mem
    simp only [execRow] at ran
    split at ran
    · rcases ih ran a mem with old | new
      · rcases split_ old with old | one
        · exact .inl old
        · exact .inr fun is => write_ (fun no => by cases no) one is
      · exact .inr new
    · cases ran
  | claim p w k ih =>
    intro s t acc evs ctl ran a mem
    simp only [execRow] at ran
    repeat' split at ran
    all_goals first
      | (cases ran; done)
      | (rcases ih _ ran a mem with old | new
         · rcases split_ old with old | one
           · exact .inl old
           · refine .inr fun is => ?_
             simp [RowEvent.accesses] at one
             subst one
             cases is
         · exact .inr new)
  | outside why =>
    intro s t acc evs ctl ran
    cases ran
  | finish c =>
    intro s t acc evs ctl ran a mem
    simp only [execRow, RowResult.ok.injEq] at ran
    rw [ran.2.1]
    exact .inl mem

/-- A read of a place in an object's state is made by a strand that holds the
object. -/
theorem state_held {a : Access} {holding : List ObjId} {t : ObjId} (root : a.place.root = .state t)
    (ok : a.admitted holding = true) : t ∈ holding := by
  unfold Access.admitted at ok
  rw [root] at ok
  exact List.contains_iff_mem.mp ok

/-- What a row's strand supplies beside the places: each frozen object under a
place that a reference the row took rests on has a route, at each access under
that place. -/
def RoutesKept (u : Machine P) (y : StrandId) (took : Place → Prop) (accesses : List Access) : Prop :=
  ∀ r h q a o, took ⟨r, []⟩ → u.store.root? r = some h → q ∈ h.places → a ∈ accesses → q.covers a.place = true →
    a.place.root = .frozen o → FrozenBorrow.Order.Keeps u y o ∧ u.liveRoot o (.frozen o) = true

/-- What a row supplies for the frozen values it reads under no place that a
reference it took rests on, as a field step from a handle does: the handle was
read before, from a place that had it when the row started, or a route keeps the
object. -/
def FrozenSourced (u : Machine P) (st : Strand P) (f : Frame P) (took : Place → Prop) (accesses : List Access) : Prop :=
  ∀ prior a rest, accesses = prior ++ a :: rest → ∀ o, a.place.root = .frozen o →
    (∀ r h q, took ⟨r, []⟩ → u.store.root? r = some h → q ∈ h.places → q.covers a.place = false) →
    HandleSource (FrozenBorrow.Order.Keeps u st.id) u st f prior a.place

theorem fit_source {as prior rest : List Access} {a : Access} (fits : ∀ a ∈ as, Fit u f home a.place)
    (keeps : RoutesKept u st.id took as) (sourced : FrozenSourced u st f took as) (split : as = prior ++ a :: rest) :
    HandleSource (FrozenBorrow.Order.Keeps u st.id) u st f prior a.place := by
  have mem : a ∈ as := by rw [split]; simp
  have fit := fits a mem
  cases root : a.place.root with
  | frozen o =>
    by_cases through : ∃ r h q, took ⟨r, []⟩ ∧ u.store.root? r = some h ∧ q ∈ h.places ∧ q.covers a.place = true
    · obtain ⟨r, h, q, taken, found, hq, cov⟩ := through
      obtain ⟨kept, live⟩ := keeps r h q a o taken found hq mem cov root
      unfold HandleSource
      rw [root]
      exact ⟨.inr kept, live⟩
    · refine sourced prior a rest split o root fun r h q taken found hq => ?_
      cases cov : q.covers a.place with
      | false => rfl
      | true => exact absurd ⟨r, h, q, taken, found, hq, cov⟩ through
  | word o => exact absurd root (fit.noWord o)
  | _ =>
    unfold HandleSource
    rw [root]
    trivial

private theorem args_sources {s : Store} {reads : List Access} {v : Held} {T : Place → Prop} (within : Within T v)
    (reads_ : ∀ a ∈ reads, T a.place) : ∀ p ∈ v.sources s reads, T p := by
  intro p hp
  unfold Held.sources at hp
  split at hp
  · exact within p hp
  · rename_i a found
    obtain rfl := List.mem_singleton.mp hp
    exact reads_ a (List.mem_of_find?_eq_some found)

section Row

variable {env : Env} {row : Row P} {t : Store} {evs : List RowEvent} {ctl : Control P} {fresh : Bool}

/-- **A row whose places fit meets the locality premise.** `from_` are
the places the row takes, and those its point has the values of. What it does not
derive is stated: the values the environment gives are no references, a
reference is bound in a binding, one bound in another activation's binding names
places of that activation, a constant holds no handle, and the objects an atomic
statement begins on are live and shared. -/
theorem row_sources {from_ : Place → Prop} (sub : ∀ p, RowReaches.Took evs p → from_ p)
    (straight : st.reach.redirect = [])
    (reach : RowReach (Fit u f home)
      (ReadHandle (st := st) u (Fit u f home) (RowEvent.accesses evs)) true row)
    (g : Grounds u f home from_) (ran : execRow st.reach row u.store [] = .ok t evs ctl)
    (keeps : (∀ a ∈ RowEvent.accesses evs, LocalTo [u.store] f.act [] a.place) →
      RoutesKept u st.id from_ (RowEvent.accesses evs))
    (sourced : FrozenSourced u st f from_ (RowEvent.accesses evs))
    (supplied : ctl.receivesValue env u f.origin = true)
    (handed : ∀ r ts b, RowEvent.refBind r ts b ∈ evs → ∃ a n, r = .binding a n ∧
      (a = f.act ∨ ∀ q ∈ ts ++ b.places, localB [u.store] a [] q = true))
    (consts : ∀ n p o, p.root = .constant n → u.store.get? p = some (.owned (.handle o)) → False)
    (shared : ∀ o h next, ctl = .atomicBegin o h next → ∀ i ∈ h.held o,
      (∃ p, u.store.get? p = some (.owned (.handle i))) → u.liveRoot i (.state i) = true) :
    RowSources env u st f evs ctl := by
  have admitted := execRow_admitted ran
  obtain ⟨control, _, _, events⟩ := reach.run straight (final := evs)
    (fun p h _ path taken found => g.values path (sub p taken) found)
    (fun p o at_ read get => ⟨p, at_, read, get, fun t root => by
      rcases admitted _ read with no | ok
      · exact absurd no (by simp [RowEvent.accesses])
      · exact state_held root (ok rfl)⟩)
    .refl (fun _ _ _ get => get) ran
  have events : ∀ e ∈ evs, EventReach (Fit u f home) e := fun e he =>
    (events e he).resolve_left List.not_mem_nil
  have fits : ∀ a ∈ RowEvent.accesses evs, Fit u f home a.place := by
    intro a ha
    obtain ⟨e, he, is⟩ := List.mem_filterMap.mp ha
    cases e with
    | access b v => cases is; exact (events _ he).1
    | refBind => cases is
  have keeps := keeps fun a ha => (fits a ha).near
  have picked : ∀ o, ReadHandle (st := st) u (Fit u f home) (RowEvent.accesses evs) o →
      SelectsHandle (FrozenBorrow.Order.Keeps u st.id) u.store st f (ReadIn (RowEvent.accesses evs)) o := by
    rintro o ⟨p, fit, read, get, held⟩
    have has : o ∈ (Held.owned (.handle o)).handleList := List.mem_cons_self
    have near : LocalTo [u.store] f.act st.reach.redirect p := by rw [straight]; exact fit.near
    cases root : p.root with
    | binding a n => exact .selected read near get has (.inl ⟨a, n, root⟩)
    | state i => exact .selected read near get has (.inr ⟨i, root, held i root⟩)
    | frozen i =>
      obtain ⟨prior, rest, split⟩ := List.append_of_mem read
      have source := fit_source fits keeps sourced split
      unfold HandleSource at source
      simp only [root] at source
      rcases source.1 with selected | kept
      · refine .frozen (selected.mono (fun _ => id) fun q before => ?_) read root get has
        rw [split]
        exact List.mem_append_left _ before
      · exact .field kept read root get has
    | word i => exact absurd root (fit.noWord i)
    | constant n => exact (consts n p o root get).elim
  refine ⟨supplied, List.all_eq_true.mpr fun e he => ?_, ⟨fun prior a rest split => fit_source fits keeps sourced split, ?_⟩,
    ?_, ?_⟩
  · cases e with
    | access a v =>
      have claim := (events _ he).2
      simp [RowEvent.validOrigin, claim]
    | refBind r ts b =>
      obtain ⟨a, n, rfl, own | names⟩ := handed r ts b he
      · simp [RowEvent.validOrigin, own]
      · simp only [RowEvent.validOrigin, Bool.or_eq_true]
        exact .inr (List.all_eq_true.mpr names)
  · rw [control.words]
    exact fun _ no => by cases no
  · have picks := control.picks
    cases ctl with
    | share o dest next => exact picked o picks
    | atomicBegin o h next =>
      intro i hi
      have got := picks i hi
      obtain ⟨p, _, _, get, _⟩ := got
      exact ⟨picked i (picks i hi), shared o h next rfl i hi ⟨p, get⟩⟩
    | _ => trivial
  · intro p hp
    rw [straight]
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨e, he, mem⟩ := List.mem_flatMap.mp hp
        cases e with
        | access a v =>
          obtain rfl : p = a.place := List.mem_singleton.mp mem
          exact (events _ he).1.near
        | refBind r ts b =>
          exact ((events _ he).2 p (List.mem_append.mp mem)).near
      · exact (control.places p hp).near
    · obtain ⟨v, hv, mem⟩ := List.mem_flatMap.mp hp
      refine (args_sources (T := Fit u f home) (control.passes v hv) ?_ p mem).near
      intro a ha
      cases ctl with
      | call entry args dests resume =>
        cases dests with
        | nil =>
          simp only [Control.argumentReads] at ha
          split at ha
          · exact fits a ha
          · cases ha
        | cons => cases ha
      | _ => cases ha

end Row

/-- **A guard's test whose reads fit meets the locality premise.** -/
theorem test_sources {test : Test} {holding : List ObjId} {reads : List Access} {yes : Bool}
    (reach : TestReach (Fit u f home) test) (g : Grounds u f home (ReadIn reads))
    (ran : evalTest holding test u.store [] = .ok (yes, reads)) :
    (∀ r ∈ reads, LocalTo [u.store] f.act [] r.place) ∧
      (RoutesKept u st.id (ReadIn reads) reads →
        FrozenSourced u { st with holding := holding } f (ReadIn reads) reads →
        HandleSources (FrozenBorrow.Order.Keeps u st.id) u { st with holding := holding } f reads) := by
  have fits : ∀ a ∈ reads, Fit u f home a.place := fun a ha =>
    ((reach.run (fun p h _ path taken found => g.values path taken found) ran).2 a ha).resolve_left
      List.not_mem_nil
  exact ⟨fun r hr => (fits r hr).near, fun keeps sourced =>
    ⟨fun prior a rest split => fit_source (st := { st with holding := holding }) fits keeps sourced split,
      fun _ no => by cases no⟩⟩

#print axioms row_sources
#print axioms test_sources

end Kernel.RowPlaces
