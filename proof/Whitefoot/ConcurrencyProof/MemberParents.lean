module

public import Whitefoot.ConcurrencyProof.StorePut
public import Whitefoot.ConcurrencyProof.MemberPlaces
public import Whitefoot.ConcurrencyProof.ReplaySides
public import Whitefoot.ConcurrencyProof.SoloHeld

/-! # Whether a needed place is a map's entry (#1124)

The actual and the isolated store agree at each place a member's next
isolated step needs (`memberPlacesStable`). That does not say whether the
place's direct parent is a map: a vacant slot of an aggregate and a consumed
entry of a map read the same. A write needs it, since a map takes only
entries. `agreesNeeded` gives it for every needed place, as
`StorePut.Agrees`, to the proof about rows (`MemberRows.lean`).

A place with no path has no parent. The binding of an activation the member
began, a frozen value and a private word are protected from the outside as
whole roots, so the two stores agree at the root and below it, the parent
included. For any other place there are two cases. Where a write of the
member, in either run, was at the parent or above it, that write's place has
the protection the needed place has (`protectedWrite`), and the stores agree
at the parent. Where none was, neither run changed what kind of value the
parent holds since the member's launch, from which both runs start: a write
of the member did not reach it, and an outside write at the parent or above
would touch the needed place itself (`actualObserve`, `soloObserve`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's comparison.
-/

@[expose] public section


namespace Kernel
namespace MemberParents

open StorePut (Agrees)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : CellDomain} {start m n : Machine P} {y : StrandId}
  {k : MemberKey} {st : Strand P}

/-- The place a place's last step selects into. -/
def parent (p : Place) : Place := ⟨p.root, p.path.dropLast⟩

theorem rootCovers (p : Place) : (Place.mk p.root []).covers p = true :=
  ov_covers_iff.mpr ⟨rfl, List.nil_prefix⟩

/-- Stores that agree at a place at or above the parent agree on whether the
place is a map's entry. -/
theorem nearer {s t : Store} {p q : Place} (h : PlaceAgrees s t q)
    (above : q.covers (parent p) = true) : s.selectsEntry p = t.selectsEntry p :=
  StorePut.selectsEntry_of_observe (PlaceFrame.agrees_observe (PlaceFrame.agrees_below h above))

theorem reachedStart (hist : MemberHistory c env start m y k st) :
    Reaches c env (Machine.start c) start := by
  obtain ⟨_, s, path, step, _⟩ := hist.birth
  exact path.tail (s := .strand s) step

theorem afterStart (hist : MemberHistory c env start m y k st) : Reaches c env start m := by
  obtain ⟨_, _, _, _, path, _⟩ := hist.birth
  exact path

/-- What no outside step has in its footprint, no outside step changes. -/
theorem preserves {p : Place} (hist : MemberHistory c env start m y k st)
    (apart : OutsideFootprint c env start m y p) : OutsidePreserves c env start m y p := by
  intro u v s before step after outside
  exact memberPlaceFrame C P c env u v s p (Lineage.append (reachedStart hist) before) step
    (apart u v s before step after outside)

/-! ## A write of the member at the parent or above -/

/-- A write of the member at or above a needed place, in the actual run or in
the isolated one, is protected as the needed place is. -/
theorem protectedWrite {v : Machine P} {w : Access} {p : Place}
    (facts : MemberFacts c env J V den T m) (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n)
    (listed : ∀ x ∈ start.members, x ∈ v.members) (cover : EnclosingCover V den v y w)
    (above : w.place.covers p = true)
    (source : (∃ q, p = st.reached q) ∨ OwnRoot y p.root) (loc : Ordinary.Local m y p)
    (ord : OrdinaryRoot p.root) (held : ∀ o, p.root = .state o → o ∈ st.reach.holding) :
    PlaceAgrees m.store n.store w.place := by
  have root : p.root = w.place.root := (ov_covers_iff.mp above).1
  have path := Ordinary.onPath facts (Ordinary.advances facts hist.running)
  have ordW : OrdinaryRoot w.place.root := root ▸ ord
  have heldW : ∀ o, w.place.root = .state o → o ∈ st.reach.holding :=
    fun o h => held o (root.trans h)
  have sel : Ordinary.Selected V den start m v y st w := by
    refine ⟨listed, cover, ?_, fun act name h => loc act name (root.trans h), ordW, heldW⟩
    rcases source with ⟨q, rfl⟩ | own
    · exact .inl ⟨q, above⟩
    · exact .inr (root ▸ own)
  obtain ⟨t, _, control, agree⟩ := pos.control
  refine agree w.place ?_ (preserves hist (Ordinary.protect facts path hist sel))
  unfold MemberRetained
  cases eq : w.place.root with
  | frozen o | word o => rw [eq] at ordW; exact ordW.elim
  | state o =>
    simp only [MemberStorage, eq]
    rw [← control.2.2.1]
    exact heldW o eq
  | _ => simp only [MemberStorage, eq]

/-! ## No write of the member at the parent or above -/

/-- The actual run keeps what kind of value a place at or above a protected
one holds, where the member writes no place at or above it. -/
theorem actualObserve {p q : Place} (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st) (under : q.covers p = true)
    (apart : OutsideFootprint c env start m y p)
    (foreign : ∀ act name, q.root = .binding act name → ¬ y <+: act.1)
    (clear : ∀ (i : Nat) (e : Event) (a : Access), m.trace[i]? = some e → y <+: e.origin →
      e.kind = .access a → a.writes = true → a.place.covers q = false) :
    start.store.observe q = m.store.observe q := by
  have path := Ordinary.onPath facts (Ordinary.advances facts hist.running)
  have base := reachedStart hist
  have along : ∀ u v, Reaches c env u v → Reaches c env start u → Reaches c env v m →
      u.store.observe q = v.store.observe q := by
    intro u v steps
    induction steps with
    | refl => exact fun _ _ => rfl
    | step a b d src move rest ih =>
      intro before after
      have tail := Lineage.append rest after
      have reach := Lineage.append base before
      have here := path.step a b src reach move tail
      refine Eq.trans ?_ (ih (before.tail move) after)
      apply (PlaceFrame.step (PlaceFrame.reached reach) move).observes
      · intro e he x kind writes
        by_cases inside : y <+: a.originOf src.concerns
        · obtain ⟨origin, i, record⟩ := here.recorded e he
          exact clear i e x record (by rw [origin]; exact inside) kind writes
        · cases h : x.place.covers q with
          | false => rfl
          | true =>
            exact (apart a b src before move tail inside
              (.inl ⟨e, he, x, kind, writes, by simp [Place.overlaps, ov_covers_trans h under]⟩)).elim
      · intro act name root
        apply Classical.byContradiction
        intro changed
        by_cases inside : y <+: a.originOf src.concerns
        · exact foreign act name root (ov_prefix_trans inside (here.acts act changed).1)
        · exact apart a b src before move tail inside
            (.inr ⟨act, name, (ov_covers_iff.mp under).1.trans root, changed⟩)
  exact along start m (afterStart hist) (.refl _) (.refl _)

/-- The events a member's isolated run adds are the member's. -/
theorem soloOrigins (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (solo : StepsAlone c env.solo y (fun _ => True) start n) :
    ∀ e ∈ stepEvents start n, y <+: e.origin ∧ ∃ i : Nat, n.trace[i]? = some e := by
  obtain ⟨b, occ, rfl, starts⟩ := hist.launch
  obtain ⟨es, trace, own⟩ := PlaceSource.soloEvents occ starts
    (fun u path => ObjectPlaces.originAlong (reachedStart hist) path.reaches y)
    (fun u path => (ReplaySides.soloFacts facts hist.birth hist.running path).rows) solo
  intro e he
  have events : stepEvents b.start n = es := by
    unfold stepEvents
    rw [trace, show b.start.trace.size = b.start.trace.toList.length by simp, List.drop_left]
  rw [events] at he
  have mem : e ∈ n.trace.toList := by rw [trace]; exact List.mem_append_right _ he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨(own e he).2, i, by rw [← Array.getElem?_toList]; exact hi⟩

theorem soloObserve {q : Place} (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (solo : StepsAlone c env.solo y (fun _ => True) start n)
    (foreign : ∀ act name, q.root = .binding act name → ¬ y <+: act.1)
    (clear : ∀ e ∈ stepEvents start n, ∀ a, e.kind = .access a → a.writes = true →
      a.place.covers q = false) :
    start.store.observe q = n.store.observe q := by
  obtain ⟨b, occ, rfl, starts⟩ := hist.launch
  exact PlaceFrame.alone_observe (PlaceFrame.reached (reachedStart hist)) solo
    (fun a d pre step act name root => PlaceSource.soloActivations occ starts
      (fun u path => ObjectPlaces.originAlong (reachedStart hist) path.reaches y)
      (fun u path => (ReplaySides.soloFacts facts hist.birth hist.running path).rows) pre step
      act (foreign act name root))
    clear

theorem soloMembers (hist : MemberHistory c env start m y k st)
    (solo : StepsAlone c env.solo y (fun _ => True) start n) :
    ∀ x ∈ start.members, x ∈ n.members := by
  obtain ⟨b, occ, rfl, starts⟩ := hist.launch
  exact PlaceSource.soloMembers occ starts solo

/-! ## The needed places -/

/-- The parent of a needed place whose root is a binding, a constant or a
state. -/
theorem ordinaryEntry {p : Place} (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st) (pos : MemberPosition c env m y k st start n)
    (src : MemberSources c env V den start m n y) (need : MemberNeeds c env n y p)
    (ord : OrdinaryRoot p.root) : m.store.selectsEntry p = n.store.selectsEntry p := by
  have path := Ordinary.onPath facts (Ordinary.advances facts hist.running)
  obtain ⟨t, lookup, control, agree⟩ := pos.control
  obtain ⟨r, found, origin⟩ := src p need
  have eq := Option.some.inj (found.symm.trans lookup)
  subst r
  rcases origin with ⟨f, fs, name, _, rfl⟩ |
    ⟨next, _, ⟨act, name, rfl, _⟩ | ⟨_, _, a, _, rfl, _, _, source⟩⟩
  · simp [Store.selectsEntry, Place.binding]
  · simp [Store.selectsEntry, Place.binding]
  obtain ⟨fromReach, loc⟩ := Ordinary.selectedSource path hist control source
  by_cases own : ∃ act name, a.place.root = .binding act name ∧ y <+: act.1
  · obtain ⟨act, name, root, below⟩ := own
    refine nearer (agree (Place.binding act name) trivial
      (preserves hist (Ordinary.privateBinding hist below name))) ?_
    exact ov_covers_iff.mpr ⟨root, List.nil_prefix⟩
  have foreign : ∀ act name, (parent a.place).root = .binding act name → ¬ y <+: act.1 :=
    fun act name root below => own ⟨act, name, root, below⟩
  have under : (parent a.place).covers a.place = true := StorePut.parentCovers a.place
  have held : ∀ o, a.place.root = .state o → o ∈ st.reach.holding := by
    intro o root
    obtain ⟨r, h, storage, _⟩ := need
    have eq := Option.some.inj (h.symm.trans lookup)
    subst r
    rw [control.2.2.1]
    unfold MemberStorage at storage
    rw [root] at storage
    exact storage
  have apart := (memberOrdinaryPlaces C P Q c env J V den T m facts y k st start hist).1 n pos src
    a.place need ord
  have last := path.point m ⟨facts.reached, .refl _⟩
  by_cases actual : ∃ (i : Nat) (e : Event) (w : Access), m.trace[i]? = some e ∧ y <+: e.origin ∧
      e.kind = .access w ∧ w.writes = true ∧ w.place.covers (parent a.place) = true
  · obtain ⟨i, e, w, record, inside, kind, _, above⟩ := actual
    have root : a.place.root = w.place.root := (ov_covers_iff.mp above).1
    have program := Ordinary.notCleanup record kind (root ▸ ord) (fun o h =>
      last.live st (List.mem_of_find?_eq_some hist.current) hist.unfinished o
        (held o (root.trans h)))
    exact nearer (protectedWrite facts hist pos
      (path.members start m (reachedStart hist) (afterStart hist) (.refl _))
      (fun z l mem taken pre => facts.faithful.covered i e w z l record kind program mem taken
        (ov_prefix_trans pre inside))
      (ov_covers_trans above under) fromReach loc ord held) above
  by_cases isolated : ∃ e ∈ stepEvents start n, ∃ w, e.kind = .access w ∧ w.writes = true ∧
      w.place.covers (parent a.place) = true
  · obtain ⟨e, he, w, kind, _, above⟩ := isolated
    obtain ⟨inside, i, record⟩ := soloOrigins facts hist pos.alone e he
    have root : a.place.root = w.place.root := (ov_covers_iff.mp above).1
    have program := Ordinary.notCleanup record kind (root ▸ ord) (fun o h =>
      soloHeldObjectsLive C P Q c env J V den T m facts hist.running y k start hist.birth n
        pos.alone t lookup (control.2.1.symm.trans hist.unfinished) o
        (control.2.2.1 ▸ held o (root.trans h)))
    exact nearer (protectedWrite facts hist pos (soloMembers hist pos.alone)
      ((ReplaySides.soloFacts facts hist.birth hist.running pos.alone).cover i e w record inside
        kind program)
      (ov_covers_trans above under) fromReach loc ord held) above
  have before := actualObserve facts hist under apart foreign (fun i e w record inside kind writes => by
    cases h : w.place.covers (parent a.place) with
    | false => rfl
    | true => exact (actual ⟨i, e, w, record, inside, kind, writes, h⟩).elim)
  have alone := soloObserve facts hist pos.alone foreign (fun e he w kind writes => by
    cases h : w.place.covers (parent a.place) with
    | false => rfl
    | true => exact (isolated ⟨e, he, w, kind, writes, h⟩).elim)
  exact StorePut.selectsEntry_of_observe (before.symm.trans alone)

/-- The two stores agree at every place the member's next isolated step
needs, and on whether it is a map's entry. -/
theorem agreesNeeded (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st) (pos : MemberPosition c env m y k st start n)
    (place : ∀ p, MemberNeeds c env n y p → PlaceAgrees m.store n.store p) :
    ∀ p, MemberNeeds c env n y p → Agrees m.store n.store p := by
  intro p need
  refine ⟨place p need, ?_⟩
  obtain ⟨t, lookup, control, agree⟩ := pos.control
  have bindings : MemberBindingsAgree m n st := fun f fs frames name =>
    place _ ⟨t, lookup, trivial, .inl ⟨f, fs, name, control.1.symm.trans frames, rfl⟩⟩
  have src := memberPlaceSources C P Q c env J V den T m facts y k st start n hist pos bindings
  have object : (∃ o, p.root = .frozen o ∨ p.root = .word o) →
      m.store.selectsEntry p = n.store.selectsEntry p := by
    intro kind
    obtain ⟨kept, retained⟩ := memberObjectRoots facts hist pos src (fun q h _ => place q h) need kind
    refine nearer (agree ⟨p.root, []⟩ ?_ kept) (rootCovers (parent p))
    obtain ⟨o, root⟩ := kind
    unfold MemberRetained
    rcases root with root | root <;>
      (simp only [root]; exact retained o (by simp [root]))
  cases root : p.root with
  | frozen o => exact object ⟨o, .inl root⟩
  | word o => exact object ⟨o, .inr root⟩
  | _ => exact ordinaryEntry facts hist pos src need (by rw [root]; trivial)

end MemberParents
end Kernel
