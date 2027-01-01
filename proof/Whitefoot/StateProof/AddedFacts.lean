module

public import Whitefoot.StateProof.PointedNames
public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.Edges
public import Whitefoot.StateProof.Selections
public import Whitefoot.StateProof.Extend.ValuesFor

/-!
# Steps from two states that differ in their facts [STATE-1, STATE-3]

A site's walk adds the facts of an operation's row to the state the ordinary
step left (`siteAct`), while the formation of an edge is checked along the
ordinary steps (`State.actsFormed`). `FactsDiffer s t` says that `t` has the
nodes, roots, names and aliases of `s`, and that the names of their facts agree
but for names that begin with a program point, as those of a row's facts do.
A step takes such states to such states (`FactsDiffer.perform`), and an act is
formed in the one exactly where it is in the other (`FactsDiffer.formedIn`).

Facts matter to a step only where it chooses a name for a node of its own: it
avoids the names of the facts (`State.unused`). Every such name begins with a
word, never with a program point.
-/

@[expose] public section


namespace Kernel
namespace StateProof

/-! ## Names a step chooses -/

theorem worded_measured (x : String) : Worded ("measured " ++ x) :=
  Worded.append ⟨'m', ['e', 'a', 's', 'u', 'r', 'e', 'd', ' '], by decide, by decide⟩ x

theorem worded_target (x : String) : Worded ("target " ++ x) :=
  Worded.append ⟨'t', ['a', 'r', 'g', 'e', 't', ' '], by decide, by decide⟩ x

theorem worded_length (x : String) : Worded ("length " ++ x) :=
  Worded.append ⟨'l', ['e', 'n', 'g', 't', 'h', ' '], by decide, by decide⟩ x

theorem worded_read (x : String) : Worded ("read " ++ x) :=
  Worded.append ⟨'r', ['e', 'a', 'd', ' '], by decide, by decide⟩ x

/-- `x` with `k` primes added. -/
def primed : Nat → String → String
  | 0, x => x
  | k + 1, x => primed k (x ++ "'")

theorem Worded.prime {x : String} (h : Worded x) (k : Nat) : Worded (primed k x) := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih => exact ih (h.append "'")

/-- The search for a name not in a list passes only names in it. -/
theorem search_primed (U : List String) : ∀ (n : Nat) (x : String),
    ∃ k, freshName.go U n x = primed k x ∧ ∀ j, j < k → primed j x ∈ U
  | 0, x => ⟨0, by first | rfl | simp only [freshName.go, primed], fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, x => by
    rw [RelSubst.go_succ]
    by_cases taken : U.contains x = true
    · rw [ite_eq_left taken]
      obtain ⟨k, eq, passed⟩ := search_primed U n (x ++ "'")
      refine ⟨k + 1, eq, fun j less => ?_⟩
      cases j with
      | zero => exact List.contains_iff_mem.1 taken
      | succ j => exact passed j (Nat.lt_of_succ_lt_succ less)
    · rw [ite_eq_right taken]
      exact ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem freshName_primed (U : List String) (x : String) :
    ∃ k, freshName U x = primed k x ∧ ∀ j, j < k → primed j x ∈ U :=
  search_primed U _ x

/-- The name chosen depends only on the worded names in the list. -/
theorem freshName_agree {U V : List String} (same : ∀ y, Worded y → (y ∈ U ↔ y ∈ V)) {x : String}
    (word : Worded x) : freshName U x = freshName V x := by
  obtain ⟨k, first, before⟩ := freshName_primed U x
  obtain ⟨l, second, earlier⟩ := freshName_primed V x
  have outU := RelSubst.freshName_not_mem U x
  have outV := RelSubst.freshName_not_mem V x
  rw [first] at outU ⊢
  rw [second] at outV ⊢
  rcases Nat.lt_trichotomy k l with less | rfl | less
  · exact absurd ((same _ (word.prime k)).2 (earlier k less)) outU
  · rfl
  · exact absurd ((same _ (word.prime l)).1 (before l less)) outV

/-! ## The relation -/

variable {σ : StateSetting}

/-- `t` is `s` with other facts, whose names agree but for those that begin
with a program point. -/
def FactsDiffer (s t : State σ) : Prop :=
  (∃ F, t = { s with facts := F }) ∧ ∀ y, Worded y → (y ∈ t.facts.map (·.id) ↔ y ∈ s.facts.map (·.id))

theorem addFact_ids (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) (y : String) :
    y ∈ (st.addFact id c s src route).facts.map (·.id) ↔ y ∈ st.facts.map (·.id) ∨ y = id := by
  unfold State.addFact
  split
  · next present =>
    obtain ⟨f, mem, eq⟩ := List.any_eq_true.1 present
    refine ⟨Or.inl, fun h => h.elim (fun h => h) fun h => ?_⟩
    rw [h, ← beq_iff_eq.1 eq]
    exact List.mem_map.2 ⟨f, mem, rfl⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]

namespace FactsDiffer

variable {s t : State σ}

theorem refl (s : State σ) : FactsDiffer s s := ⟨⟨s.facts, rfl⟩, fun _ _ => Iff.rfl⟩

theorem trans {u : State σ} (h : FactsDiffer s t) (h' : FactsDiffer t u) : FactsDiffer s u := by
  refine ⟨?_, fun y word => (h'.2 y word).trans (h.2 y word)⟩
  obtain ⟨⟨F, rfl⟩, _⟩ := h
  obtain ⟨⟨G, rfl⟩, _⟩ := h'
  exact ⟨G, rfl⟩

/-- A fact of the second alone, named by a program point. -/
theorem addRight (h : FactsDiffer s t) {id : String} (point : Pointed id) (c : Cond) (f : Stated)
    (src : FactSource) (route : Option (String × String) := none) :
    FactsDiffer s (t.addFact id c f src route) := by
  refine ⟨?_, fun y word => ?_⟩
  · obtain ⟨F, eq, _⟩ := addFact_shape t id c f src route
    obtain ⟨⟨H, rfl⟩, _⟩ := h
    exact ⟨F, by rw [eq]⟩
  · rw [addFact_ids, h.2 y word]
    refine ⟨fun h => h.elim (fun h => h) fun eq => ?_, Or.inl⟩
    rw [eq] at word
    exact absurd word point.not_worded

/-! ### What both answer alike -/

theorem nodes (h : FactsDiffer s t) : t.nodes = s.nodes := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem roots (h : FactsDiffer s t) : t.roots = s.roots := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem names (h : FactsDiffer s t) : t.names = s.names := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem aliases (h : FactsDiffer s t) : t.aliases = s.aliases := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem known (h : FactsDiffer s t) : t.known = s.known := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem node? (h : FactsDiffer s t) : t.node? = s.node? := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem has (h : FactsDiffer s t) : t.has = s.has := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem tyOf (h : FactsDiffer s t) : t.tyOf = s.tyOf := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem canon (h : FactsDiffer s t) : t.canon = s.canon := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem rootVer (h : FactsDiffer s t) : t.rootVer = s.rootVer := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem termOf (h : FactsDiffer s t) : t.termOf = s.termOf := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem isVal (h : FactsDiffer s t) : t.isVal = s.isVal := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem isVer (h : FactsDiffer s t) : t.isVer = s.isVer := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem formal? (h : FactsDiffer s t) : t.formal? = s.formal? := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem projectionOf (h : FactsDiffer s t) : t.projectionOf = s.projectionOf := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem rangeSource (h : FactsDiffer s t) : t.rangeSource = s.rangeSource := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem writeSource (h : FactsDiffer s t) : t.writeSource = s.writeSource := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem writeVersion (h : FactsDiffer s t) : t.writeVersion = s.writeVersion := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem canonTerm (h : FactsDiffer s t) : t.canonTerm = s.canonTerm := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem canonWrite (h : FactsDiffer s t) : t.canonWrite = s.canonWrite := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem sliceTarget (h : FactsDiffer s t) : t.sliceTarget = s.sliceTarget := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem entriesTarget (h : FactsDiffer s t) : t.entriesTarget = s.entriesTarget := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem partTarget (h : FactsDiffer s t) : t.partTarget = s.partTarget := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem readsValues (h : FactsDiffer s t) : t.readsValues = s.readsValues := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem positionMatches (h : FactsDiffer s t) : t.positionMatches = s.positionMatches := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem olderAt (h : FactsDiffer s t) : t.olderAt = s.olderAt := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem unwritten (h : FactsDiffer s t) : t.unwritten = s.unwritten := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem writtenAt (h : FactsDiffer s t) : t.writtenAt = s.writtenAt := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem readTargets (h : FactsDiffer s t) : t.readTargets = s.readTargets := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem offsetHeld (h : FactsDiffer s t) : t.offsetHeld = s.offsetHeld := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl
theorem plainSource (h : FactsDiffer s t) : t.plainSource = s.plainSource := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl

theorem olderReadAt (h : FactsDiffer s t) (ty : σ.Ty) (n : Nat) : t.olderRead ty n = s.olderRead ty n := by
  induction n with
  | zero =>
    funext ver path
    simp only [State.olderRead, h.olderAt]
  | succ n ih =>
    funext ver path
    simp only [State.olderRead, h.olderAt, h.unwritten, h.writtenAt, h.node?, ih]

theorem olderRead (h : FactsDiffer s t) : t.olderRead = s.olderRead :=
  funext fun ty => funext fun n => h.olderReadAt ty n

theorem targetsVia (h : FactsDiffer s t) (holds : Cond → Bool) (n : Nat) :
    t.targetsVia holds n = s.targetsVia holds n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [State.targetsVia, h.node?, h.canon, ih]

theorem targetsOf (h : FactsDiffer s t) : t.targetsOf = s.targetsOf := by
  funext n
  exact h.targetsVia (fun _ => true) n

theorem locationsIn (h : FactsDiffer s t) (keep : RefTarget → Bool)
    (saved : RefTarget → HeaderLoc → Option HeaderLoc) (n : Nat) :
    t.locationsIn keep saved n = s.locationsIn keep saved n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x seen
    simp only [State.locationsIn, h.targetsOf, h.nodes, h.tyOf, ih]

theorem locationsOf (h : FactsDiffer s t) : t.locationsOf = s.locationsOf := by
  funext selected x
  unfold State.locationsOf
  rw [h.locationsIn, h.nodes]

theorem targetsKnown (h : FactsDiffer s t) (n : Nat) : t.targetsKnown n = s.targetsKnown n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [State.targetsKnown, h.node?, h.canon, ih]

theorem placesKnown (h : FactsDiffer s t) : t.placesKnown = s.placesKnown := by
  funext x
  unfold State.placesKnown
  rw [h.nodes, h.targetsKnown]

theorem statedBy (h : FactsDiffer s t) (n : Nat) : t.statedBy n = s.statedBy n := by
  induction n with
  | zero =>
    funext x
    simp only [State.statedBy, h.canon]
  | succ n ih =>
    funext x
    simp only [State.statedBy, h.node?, h.canon, h.termOf, ih]

theorem rowCovers (h : FactsDiffer s t) : ∀ (row path : SPath), t.rowCovers row path = s.rowCovers row path
  | [], _ => by simp [State.rowCovers]
  | r :: row, [] => by simp [State.rowCovers]
  | r :: row, step :: path => by
    have ih := h.rowCovers row path
    cases r <;> cases step <;> simp [State.rowCovers, ih, h.positionMatches]

theorem matchesSteps (h : FactsDiffer s t) (kept : Term → Bool) : ∀ (steps : List SStep) (e : Term),
    State.pathNames.matchesSteps t kept e steps = State.pathNames.matchesSteps s kept e steps := by
  intro steps
  induction steps with
  | nil =>
    intro e
    cases e with
    | deref b => cases b <;> simp [State.pathNames.matchesSteps]
    | _ => simp [State.pathNames.matchesSteps]
  | cons step steps ih =>
    intro e
    cases step <;> cases e <;> simp [State.pathNames.matchesSteps, ih, h.positionMatches]

theorem pathNames (h : FactsDiffer s t) : t.pathNames = s.pathNames := by
  funext kept path e
  unfold State.pathNames
  exact h.matchesSteps kept _ e

theorem versionRead (h : FactsDiffer s t) : t.versionRead = s.versionRead := by
  have rows : t.rowCovers = s.rowCovers := funext fun row => funext fun path => h.rowCovers row path
  funext root path
  unfold State.versionRead
  rw [h.formal?, h.pathNames, rows]

theorem measureKnown (h : FactsDiffer s t) : t.measureKnown = s.measureKnown := by
  have rows : t.rowCovers = s.rowCovers := funext fun row => funext fun path => h.rowCovers row path
  funext root path m
  unfold State.measureKnown
  rw [h.formal?, h.pathNames, rows]

theorem refReadAt (h : FactsDiffer s t) : @State.refReadAt σ t = @State.refReadAt σ s := by
  funext ty ref suffix origin target m
  unfold State.refReadAt State.refReadVersion
  rw [h.rootVer, h.isVer, h.isVal, h.versionRead, h.measureKnown, h.tyOf, h.plainSource, h.offsetHeld,
    h.rangeSource]

theorem refReads (h : FactsDiffer s t) : @State.refReads σ t = @State.refReads σ s := by
  funext ref suffix m
  unfold State.refReads
  rw [h.canon, h.tyOf, h.readTargets, h.refReadAt]

theorem unused (h : FactsDiffer s t) {base : String} (word : Worded base) (extra : List String) :
    t.unused base extra = s.unused base extra := by
  unfold State.unused
  rw [h.nodes, h.aliases, h.roots]
  refine freshName_agree (fun y worded => ?_) word
  simp only [List.mem_append, h.2 y worded]

theorem measuredName (h : FactsDiffer s t) (name : String) : t.measuredName name = s.measuredName name :=
  h.unused (worded_measured name) [name]

theorem formationTarget (h : FactsDiffer s t) (name : String) :
    t.formationTarget name = s.formationTarget name :=
  h.unused (worded_target name) [name]

theorem readKey (h : FactsDiffer s t) (ver : String) (p : SPath) : t.readKey ver p = s.readKey ver p := by
  unfold State.readKey
  dsimp only
  rw [h.canon, h.aliases]
  split
  · exact h.unused (worded_read _) []
  · rfl

/-- **An act is formed in the one exactly where it is in the other.** -/
theorem formedIn (h : FactsDiffer s t) (act : Act σ) : act.formedIn t = act.formedIn s := by
  have targets := h.targetsOf
  have places := h.placesKnown
  have reads := h.refReads
  obtain ⟨⟨F, rfl⟩, _⟩ := h
  cases act <;> simp only [Act.formedIn, targets, places, reads] <;> rfl

end FactsDiffer

/-! ## The facts a step adds to both -/

/-- `t` is `s` with other facts, and the two have the same facts beside those
whose names `N` holds of. With the names of `t`'s own facts for `N`, a step adds
to both the facts that are new to `t`. -/
structure Differ (N : String → Prop) (s t : State σ) : Prop where
  facts : FactsDiffer s t
  same : ∀ f : Fact, ¬ N f.id → (f ∈ t.facts ↔ f ∈ s.facts)

theorem mem_addFact (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) (f : Fact) :
    f ∈ (st.addFact id c s src route).facts ↔
      f ∈ st.facts ∨
        (f = { id, cond := c, stated := s, source := src, route } ∧ id ∉ st.facts.map (·.id)) := by
  unfold State.addFact
  split
  · next present =>
    obtain ⟨g, mem, eq⟩ := List.any_eq_true.1 present
    exact ⟨Or.inl, fun h => h.elim (fun h => h) fun h =>
      absurd (List.mem_map.2 ⟨g, mem, beq_iff_eq.1 eq⟩) h.2⟩
  · next absent =>
    have new : id ∉ st.facts.map (·.id) := fun mem => by
      obtain ⟨g, inside, eq⟩ := List.mem_map.1 mem
      exact absent (List.any_eq_true.2 ⟨g, inside, beq_iff_eq.2 eq⟩)
    simp only [List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.imp_right fun h => ⟨h, new⟩, fun h => h.imp_right fun h => h.1⟩

namespace Differ

variable {N : String → Prop} {s t : State σ}

theorem change (h : Differ N s t) {s' t' : State σ} (shape : ∃ F, t' = { s' with facts := F })
    (left : s'.facts = s.facts) (right : t'.facts = t.facts) : Differ N s' t' :=
  ⟨⟨shape, fun y word => by rw [left, right]; exact h.facts.2 y word⟩,
    fun f off => by rw [left, right]; exact h.same f off⟩

theorem ids (h : Differ N s t) {id : String} (off : ¬ N id) :
    id ∈ t.facts.map (·.id) ↔ id ∈ s.facts.map (·.id) := by
  constructor <;> intro mem
  · obtain ⟨f, inside, rfl⟩ := List.mem_map.1 mem
    exact List.mem_map.2 ⟨f, (h.same f off).1 inside, rfl⟩
  · obtain ⟨f, inside, rfl⟩ := List.mem_map.1 mem
    exact List.mem_map.2 ⟨f, (h.same f off).2 inside, rfl⟩

theorem addFact (h : Differ N s t) (id : String) (c : Cond) (f : Stated) (src : FactSource)
    (route : Option (String × String) := none) :
    Differ N (s.addFact id c f src route) (t.addFact id c f src route) := by
  refine ⟨⟨?_, fun y word => ?_⟩, fun g off => ?_⟩
  · obtain ⟨F, eq, _⟩ := addFact_shape t id c f src route
    obtain ⟨G, eq', _⟩ := addFact_shape s id c f src route
    obtain ⟨⟨H, rfl⟩, _⟩ := h.facts
    exact ⟨F, by rw [eq, eq']⟩
  · rw [addFact_ids, addFact_ids, h.facts.2 y word]
  · rw [mem_addFact, mem_addFact, h.same g off]
    constructor <;> rintro (old | ⟨rfl, new⟩)
    · exact .inl old
    · exact .inr ⟨rfl, fun mem => new ((h.ids off).2 mem)⟩
    · exact .inl old
    · exact .inr ⟨rfl, fun mem => new ((h.ids off).1 mem)⟩

theorem foldl {α : Type} {f : State σ → α → State σ}
    (step : ∀ (s t : State σ) (a : α), Differ N s t → Differ N (f s a) (f t a)) :
    ∀ (l : List α) {s t : State σ}, Differ N s t → Differ N (l.foldl f s) (l.foldl f t)
  | [], _, _, h => h
  | a :: l, _, _, h => foldl step l (step _ _ a h)

/-! ### Changes of both -/

theorem addNode (h : Differ N s t) (name : String) (k : NodeKind) (ty : σ.Ty) :
    Differ N (s.addNode name k ty) (t.addNode name k ty) := by
  unfold State.addNode
  rw [h.facts.has]
  split
  · exact h
  · exact h.change (by obtain ⟨⟨F, rfl⟩, _⟩ := h.facts; exact ⟨F, rfl⟩) rfl rfl

theorem alias (h : Differ N s t) (name x : String) : Differ N (s.alias name x) (t.alias name x) := by
  unfold State.alias
  rw [h.facts.has, h.facts.canon]
  split
  · exact h
  · exact h.change (by obtain ⟨⟨F, rfl⟩, _⟩ := h.facts; exact ⟨F, rfl⟩) rfl rfl

theorem setRoot (h : Differ N s t) (r ver : String) : Differ N (s.setRoot r ver) (t.setRoot r ver) :=
  h.change (by obtain ⟨⟨F, rfl⟩, _⟩ := h.facts; exact ⟨F, rfl⟩) rfl rfl

theorem withNames (h : Differ N s t) (names : List (String × String)) :
    Differ N { s with names } { t with names } :=
  h.change (by obtain ⟨⟨F, rfl⟩, _⟩ := h.facts; exact ⟨F, rfl⟩) rfl rfl

theorem addTypeFacts (h : Differ N s t) (site value : String) (ty : σ.Ty) :
    Differ N (s.addTypeFacts site value ty) (t.addTypeFacts site value ty) := by
  unfold State.addTypeFacts
  refine foldl (fun s t a h => ?_) _ h
  obtain ⟨f, i⟩ := a
  exact h.addFact _ _ _ _ _

theorem addValue (h : Differ N s t) (name : String) (v : SVal) (ty : σ.Ty) :
    Differ N (s.addValue name v ty) (t.addValue name v ty) := by
  unfold State.addValue
  rw [h.facts.has]
  split
  · exact h
  · exact (h.addNode _ _ _).addTypeFacts _ _ _

theorem readVer (h : Differ N s t) (name ver : String) (path : SPath) :
    Differ N (s.readVer name ver path) (t.readVer name ver path) := by
  unfold State.readVer
  dsimp only
  rw [h.facts.canon, h.facts.tyOf, h.facts.nodes, h.facts.olderRead]
  repeat' split
  all_goals first
    | exact h
    | exact (h.alias _ _).addTypeFacts _ _ _
    | exact h.addValue _ _ _
    | (simp_all; done)

theorem addSame (h : Differ N s t) (name : String) (sv : SVal) (ty : σ.Ty) :
    Differ N (s.addSame name sv ty) (t.addSame name sv ty) := by
  unfold State.addSame
  rw [h.facts.nodes]
  repeat' split
  all_goals first
    | exact (h.alias _ _).addTypeFacts _ _ _
    | exact h.addValue _ _ _
    | (simp_all; done)

theorem readInto (h : Differ N s t) (name root : String) (path : SPath) :
    Differ N (s.readInto name root path) (t.readInto name root path) := by
  unfold State.readInto
  rw [h.facts.rootVer, h.facts.projectionOf, h.facts.tyOf, h.facts.rangeSource, h.facts.canon]
  repeat' split
  all_goals first
    | exact h
    | exact h.readVer _ _ _
    | exact h.addValue _ _ _
    | (simp_all; done)

theorem applyRow (h : Differ N s t) (name r : String) (args : List String) (ty : σ.Ty) :
    Differ N (s.applyRow name r args ty) (t.applyRow name r args ty) := by
  unfold State.applyRow
  dsimp only
  rw [h.facts.canon, h.facts.nodes]
  have made := h.addValue name (.row r (args.map s.canon)) ty
  rw [made.facts.termOf]
  repeat' split
  all_goals first
    | exact h.alias _ _
    | (refine foldl (fun s t a h => ?_) _ made
       obtain ⟨f, i⟩ := a
       exact h.addFact _ _ _ _ _)
    | (simp_all; done)

theorem measureRead (h : Differ N s t) (name x m : String) (linked : Bool) :
    Differ N (s.measureRead name x m linked) (t.measureRead name x m linked) := by
  unfold State.measureRead
  dsimp only
  rw [h.facts.canon, h.facts.tyOf]
  repeat' split
  all_goals first
    | exact h
    | (refine foldl (fun s t a h => ?_) _ (h.addValue _ _ _)
       obtain ⟨f, i⟩ := a
       exact h.addFact _ _ _ _ _)
    | (simp_all; done)

theorem measureOf (h : Differ N s t) (name x m : String) :
    Differ N (s.measureOf name x m) (t.measureOf name x m) := by
  unfold State.measureOf
  dsimp only
  rw [h.facts.canon, h.facts.tyOf, (h.addSame name (.measure (s.canon x) m) (σ.int 64 false)).facts.canon]
  repeat' split
  all_goals first
    | exact h
    | (refine foldl (fun s t a h => ?_) _ (h.addSame _ _ _)
       obtain ⟨f, i⟩ := a
       exact h.addFact _ _ _ _ _)
    | (simp_all; done)

theorem constRoot (h : Differ N s t) (c : String) : Differ N (s.constRoot c) (t.constRoot c) := by
  unfold State.constRoot
  dsimp only
  rw [h.facts.rootVer]
  repeat' split
  all_goals first
    | exact h
    | exact (h.addNode _ _ _).setRoot _ _
    | (simp_all; done)

theorem constRead (h : Differ N s t) (name c : String) :
    Differ N (s.constRead name c) (t.constRead name c) := by
  have read := (h.constRoot c).readInto name (State.constRootName c) []
  unfold State.constRead
  dsimp only
  rw [read.facts.canon]
  repeat' split
  all_goals first
    | exact (read.addFact _ _ _ _ _).addFact _ _ _ _ _
    | exact read
    | (simp_all; done)

theorem readPlace (h : Differ N s t) (name root : String) (path : SPath) :
    Differ N (s.readPlace name root path) (t.readPlace name root path) := by
  unfold State.readPlace
  rw [h.facts.versionRead, h.facts.rootVer, h.facts.tyOf]
  repeat' split
  all_goals first
    | exact h.readInto _ _ _
    | exact h.addValue _ _ _
    | exact h
    | (simp_all; done)

theorem readMeasured (h : Differ N s t) (name root : String) (path : SPath) (m : String) :
    Differ N (s.readMeasured name root path m) (t.readMeasured name root path m) := by
  unfold State.readMeasured
  dsimp only
  rw [h.facts.versionRead, h.facts.measureKnown, h.facts.rootVer, h.facts.tyOf, h.facts.projectionOf,
    h.facts.rangeSource, h.facts.canon, h.facts.nodes]
  repeat' split
  all_goals first
    | exact h.readPlace _ _ _
    | exact h
    | exact h.alias _ _
    | exact h.addNode _ _ _
    | (simp_all; done)

theorem readThrough (h : Differ N s t) (name ref : String) (path : SPath) :
    Differ N (s.readThrough name ref path) (t.readThrough name ref path) := by
  unfold State.readThrough
  dsimp only [Id.run, pure, bind]
  rw [h.facts.refReads, h.facts.nodes]
  repeat' split
  all_goals first
    | exact h
    | exact h.readVer _ _ _
    | exact (h.alias _ _).addTypeFacts _ _ _
    | exact h.addValue _ _ _
    | (simp_all; done)

theorem readMeasuredThrough (h : Differ N s t) (name ref : String) (path : SPath) (m : String) :
    Differ N (s.readMeasuredThrough name ref path m) (t.readMeasuredThrough name ref path m) := by
  unfold State.readMeasuredThrough
  rw [h.facts.refReads, h.facts.nodes]
  repeat' split
  all_goals first
    | exact h.readThrough _ _ _
    | exact h
    | exact h.alias _ _
    | exact h.addNode _ _ _
    | (simp_all; done)

/-- The extent a formation states of the place it selects. -/
theorem extent (h : Differ N s t) (name selected root : String) (path : SPath) (e : Term) (id : String) :
    Differ N
      (((s.readPlace selected root path).measureRead
        ((s.readPlace selected root path).unused ("length " ++ name)) selected "len").addFact id []
          (.rel (.cmp .eq (.name ((s.readPlace selected root path).unused ("length " ++ name))) e)) .formation)
      (((t.readPlace selected root path).measureRead
        ((t.readPlace selected root path).unused ("length " ++ name)) selected "len").addFact id []
          (.rel (.cmp .eq (.name ((t.readPlace selected root path).unused ("length " ++ name))) e)) .formation) := by
  have read := h.readPlace selected root path
  rw [read.facts.unused (worded_length name) []]
  exact (read.measureRead _ _ _ _).addFact _ _ _ _ _

theorem formRef (h : Differ N s t) (name root : String) (path : SPath) (ty : σ.Ty) (e : Option Term) :
    Differ N (s.formRef name root path ty e) (t.formRef name root path ty e) := by
  unfold State.formRef
  dsimp only
  rw [h.facts.rootVer, h.facts.canon, h.facts.projectionOf, h.facts.formationTarget]
  repeat' split
  all_goals first
    | exact (h.addValue _ _ _).extent name _ root path _ _
    | exact h.addValue _ _ _
    | exact h
    | (simp_all; done)

theorem formRange (h : Differ N s t) (name length root : String) (path : SPath) (ty : σ.Ty)
    (selector : Capture) (e : Term) :
    Differ N (s.formRange name length root path ty selector e)
      (t.formRange name length root path ty selector e) := by
  unfold State.formRange
  dsimp only
  rw [h.facts.rootVer, h.facts.canon, h.facts.projectionOf, h.facts.formal?]
  repeat' split
  all_goals first
    | exact h
    | exact ((h.addValue _ _ _).addValue _ _ _).addFact _ _ _ _ _
    | (simp_all; done)

theorem slice (h : Differ N s t) (name length ref : String) (mode : RangeMode) (lo hi : String) (ty : σ.Ty)
    (e : Term) : Differ N (s.slice name length ref mode lo hi ty e) (t.slice name length ref mode lo hi ty e) := by
  unfold State.slice
  dsimp only
  rw [h.facts.targetsOf, h.facts.nodes, h.facts.sliceTarget, h.facts.canon]
  exact ((h.addValue _ _ _).addValue _ _ _).addFact _ _ _ _ _

theorem selectEntries (h : Differ N s t) (name length map set : String) (ty : σ.Ty) (e : Term) :
    Differ N (s.selectEntries name length map set ty e) (t.selectEntries name length map set ty e) := by
  unfold State.selectEntries
  dsimp only
  rw [h.facts.targetsOf, h.facts.nodes, h.facts.entriesTarget, h.facts.canon]
  exact ((h.addValue _ _ _).addValue _ _ _).addFact _ _ _ _ _

theorem refPart (h : Differ N s t) (name ref : String) (path : SPath) (ty : σ.Ty) :
    Differ N (s.refPart name ref path ty) (t.refPart name ref path ty) := by
  unfold State.refPart
  dsimp only
  rw [h.facts.targetsOf, h.facts.nodes, h.facts.partTarget, h.facts.canon]
  exact h.addValue _ _ _

theorem declare (h : Differ N s t) (x root v ver : String) :
    Differ N (s.declare x root v ver) (t.declare x root v ver) := by
  unfold State.declare
  dsimp only
  rw [h.facts.canon, h.facts.tyOf, h.facts.names]
  cases s.tyOf (s.canon v) with
  | none => exact h
  | some ty =>
    exact ((h.addNode ver (.ver (.value (s.canon v))) ty).setRoot root ver).withNames ((x, root) :: s.names)

theorem write (h : Differ N s t) (root : String) (place : SPath) (w : WriteKind) (ver : String) :
    Differ N (s.write root place w ver) (t.write root place w ver) := by
  unfold State.write
  dsimp only
  rw [h.facts.rootVer, h.facts.tyOf, h.facts.writeVersion]
  repeat' split
  all_goals first
    | exact h
    | exact (h.addNode _ _ _).setRoot _ _
    | (simp_all; done)

theorem writeThrough (h : Differ N s t) (ref : String) (targets : List RefTarget) (place : SPath)
    (w : WriteKind) (ver : String) (region : State.ThroughSource) :
    Differ N (s.writeThrough ref targets place w ver region) (t.writeThrough ref targets place w ver region) := by
  unfold State.writeThrough
  refine foldl (fun s t a h => ?_) _ h
  obtain ⟨target, i⟩ := a
  dsimp only
  rw [h.facts.rootVer, h.facts.tyOf, h.facts.writeSource, h.facts.writeVersion]
  repeat' split
  all_goals first
    | exact h
    | exact ((h.addNode _ _ _).addNode _ _ _).setRoot _ _
    | (simp_all; done)

theorem branch (h : Differ N s t) (c : String) (truth : Bool) (site : String) :
    Differ N (s.branch c truth site) (t.branch c truth site) := by
  unfold State.branch
  dsimp only
  rw [h.facts.nodes, h.facts.statedBy]
  exact h.addFact _ _ _ _ _

theorem arm (h : Differ N s t) (x : String) (arms : List ArmPattern) (k : Nat) (site : String) :
    Differ N (s.arm x arms k site) (t.arm x arms k site) := by
  unfold State.arm
  dsimp only
  rw [h.facts.canon]
  generalize arms[k]? = found
  rcases found with _ | (v | e | _)
  · exact h
  · exact h.addFact _ _ _ _ _
  · exact h.addFact _ _ _ _ _
  · refine foldl (fun s t a h => ?_) _ h
    obtain ⟨p, i⟩ := a
    cases p with
    | variant v => exact h.addFact _ _ _ _ _
    | literal e => exact h.addFact _ _ _ _ _
    | other => exact h

theorem addRead (h : Differ N s t) (id : String) (c : Cond) (f : Stated) (src : FactSource)
    (route : Option (String × String) := none) :
    Differ N (s.addRead id c f src route) (t.addRead id c f src route) := by
  unfold State.addRead
  rw [h.facts.readsValues, h.facts.isVal]
  split
  · exact h.addFact _ _ _ _ _
  · exact h

theorem leave (h : Differ N s t) (root : String) : Differ N (s.leave root) (t.leave root) :=
  h.change (by obtain ⟨⟨F, rfl⟩, _⟩ := h.facts; exact ⟨F, rfl⟩) rfl rfl

theorem forget (h : Differ N s t) (root : String) :
    Differ N { s with known := s.known.filter (·.1 != root) }
      { t with known := t.known.filter (·.1 != root) } :=
  h.change (by obtain ⟨⟨F, rfl⟩, _⟩ := h.facts; exact ⟨F, rfl⟩) rfl rfl

theorem atomicEntry (h : Differ N s t) (root ver : String) (ty : σ.Ty) (site : String) :
    Differ N (s.atomicEntry root ver ty site) (t.atomicEntry root ver ty site) := by
  have read := (((h.addNode ver (.ver .base) ty).setRoot root ver).forget root).readInto
    (versionReadName ver []) root []
  unfold State.atomicEntry
  dsimp only
  rw [read.facts.canon]
  refine foldl (fun s t a h => ?_) _ read
  obtain ⟨c, i⟩ := a
  dsimp only
  repeat' split
  all_goals first
    | exact h.addRead _ _ _ _ _
    | exact h
    | (simp_all; done)

end Differ

/-- One name of a map that asks for no referent. -/
theorem nameStep_unasked (ev : String → Option String) {st : State σ} {m : ReadMap} (none_ : Unasked m)
    {x r ver : String} (named : st.names.lookup x = some r) (at_ : st.rootVer r = some ver)
    (version : st.isVer ver = true) :
    (Extend.nameStep ev (st, m) x).1 = st.readInto (st.readKey ver []) r [] ∧
      Unasked (Extend.nameStep ev (st, m) x).2 ∧
      (Extend.nameStep ev (st, m) x).2.name = fun y =>
        if y == x then some ((st.readInto (st.readKey ver []) r []).canon (st.readKey ver [])) else m.name y := by
  have asked : ∀ g : String → Option String, Unasked { m with name := g } :=
    fun g => ⟨none_.requests, none_.inputs, none_.deref, none_.entryDeref⟩
  unfold Extend.nameStep
  simp only [named, at_, version, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals first
    | exact ⟨(mapSelections_unasked (asked _) _ _ _ _ _ _).1, (mapSelections_unasked (asked _) _ _ _ _ _ _).2,
        Extend.mapSelections_name _ _ _ _ _ _ _ _⟩
    | exact ⟨rfl, asked _, rfl⟩
    | (rw [mapAlternatives_unasked (asked _)]
       exact ⟨rfl, asked _, rfl⟩)
    | (simp_all; done)

/-- Where a name has no version, its step leaves everything. -/
theorem nameStep_skip (ev : String → Option String) {st : State σ} {m : ReadMap} {x : String}
    (no : ∀ r ver, st.names.lookup x = some r → st.rootVer r = some ver → st.isVer ver = false) :
    Extend.nameStep ev (st, m) x = (st, m) := by
  unfold Extend.nameStep
  dsimp only
  cases named : st.names.lookup x with
  | none => rfl
  | some r =>
    cases at_ : st.rootVer r with
    | none => simp only [at_]
    | some ver => simp only [at_, no r ver named at_, Bool.not_false, ↓reduceIte]

namespace Differ

variable {N : String → Prop} {s t : State σ}

/-- Two walks over names that ask for no referent. -/
def Walks (N : String → Prop) (a b : State σ × ReadMap) : Prop :=
  Differ N a.1 b.1 ∧ b.2.name = a.2.name ∧ Unasked a.2 ∧ Unasked b.2

theorem nameStep (ev : String → Option String) {a b : State σ × ReadMap} (h : Walks N a b) (x : String) :
    Walks N (Extend.nameStep ev a x) (Extend.nameStep ev b x) := by
  obtain ⟨s, m⟩ := a
  obtain ⟨t, n⟩ := b
  obtain ⟨h, names, left, right⟩ := h
  dsimp only at h names left right
  by_cases found : ∃ r ver, s.names.lookup x = some r ∧ s.rootVer r = some ver ∧ s.isVer ver = true
  · obtain ⟨r, ver, named, at_, version⟩ := found
    have one := nameStep_unasked ev left named at_ version
    have two := nameStep_unasked ev (st := t) right (by rw [h.facts.names]; exact named)
      (by rw [h.facts.rootVer]; exact at_)
      (by rw [h.facts.isVer]; exact version)
    have read := h.readInto (s.readKey ver []) r []
    refine ⟨?_, ?_, one.2.1, two.2.1⟩
    · rw [one.1, two.1, h.facts.readKey]
      exact read
    · rw [one.2.2, two.2.2, h.facts.readKey, read.facts.canon, names]
  · have none_ : ∀ r ver, s.names.lookup x = some r → s.rootVer r = some ver → s.isVer ver = false := by
      intro r ver named at_
      cases version : s.isVer ver with
      | false => rfl
      | true => exact absurd ⟨r, ver, named, at_, version⟩ found
    rw [nameStep_skip ev none_, nameStep_skip ev (st := t) (by
      rw [h.facts.names, h.facts.rootVer, h.facts.isVer]; exact none_)]
    exact ⟨h, names, left, right⟩

theorem valuesFor (h : Differ N s t) (xs : List String) :
    Walks N (s.valuesFor xs (fun _ => none) (some [])) (t.valuesFor xs (fun _ => none) (some [])) := by
  rw [Extend.valuesFor_eq, Extend.valuesFor_eq]
  have go : ∀ (l : List String) (a b : State σ × ReadMap), Walks N a b →
      Walks N (l.foldl (Extend.nameStep fun _ => none) a) (l.foldl (Extend.nameStep fun _ => none) b) := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons x l ih => exact fun a b h => ih _ _ (nameStep _ h x)
  exact go _ _ _ ⟨h, rfl, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩⟩

theorem binderEdge (h : Differ N s t) (x upper : String) (inside : Bool) (site : String) :
    Differ N (s.binderEdge x upper inside site) (t.binderEdge x upper inside site) := by
  have walks := h.valuesFor [x, upper]
  unfold State.binderEdge
  generalize s.valuesFor [x, upper] (fun _ => none) (some []) = a at walks ⊢
  generalize t.valuesFor [x, upper] (fun _ => none) (some []) = b at walks ⊢
  obtain ⟨s', m⟩ := a
  obtain ⟨t', n⟩ := b
  obtain ⟨h, names, _⟩ := walks
  dsimp only at h names ⊢
  rw [names, h.facts.termOf]
  repeat' split
  all_goals first
    | exact h.addFact _ _ _ _ _
    | exact h
    | (simp_all; done)

/-! ## A step -/

/-- **A step keeps the relation.** -/
theorem perform (h : Differ N s t) (act : Act σ) : Differ N (s.perform act) (t.perform act) := by
  cases act with
  | lit name w ty => exact h.addValue _ _ _
  | read name root path => exact h.readPlace _ _ _
  | readThrough name ref path => exact h.readThrough _ _ _
  | row name r args ty => exact h.applyRow _ _ _ _
  | construct name tag fields ty =>
    dsimp only [State.perform]
    rw [h.facts.canon]
    exact h.addValue _ _ _
  | measureThrough name ref path m =>
    dsimp only [State.perform]
    rw [h.facts.measuredName]
    exact (h.readMeasuredThrough _ _ _ _).measureOf _ _ _
  | measureAt name root path m =>
    dsimp only [State.perform]
    rw [h.facts.measuredName]
    exact (h.readMeasured _ _ _ _).measureOf _ _ _
  | lengthOf name ref =>
    dsimp only [State.perform]
    rw [h.facts.canon]
    exact h.addSame _ _ _
  | constant name c => exact h.constRead _ _
  | own name ty => exact h.addValue _ _ _
  | form name root path ty e => exact h.formRef _ _ _ _ _
  | formRange name len root path ty sel e =>
    dsimp only [State.perform]
    rw [h.facts.canonTerm]
    exact h.formRange _ _ _ _ _ _ _
  | refPart name ref path ty => exact h.refPart _ _ _ _
  | slice name len ref mode lo hi ty e =>
    dsimp only [State.perform]
    rw [h.facts.canonTerm]
    exact h.slice _ _ _ _ _ _ _ _
  | entries name len map set ty e =>
    dsimp only [State.perform]
    rw [h.facts.canonTerm]
    exact h.selectEntries _ _ _ _ _ _
  | declare x root v ver => exact h.declare _ _ _ _
  | write root place w ver =>
    dsimp only [State.perform]
    rw [h.facts.canon, h.facts.canonWrite]
    exact h.write _ _ _ _
  | through ref place w ver =>
    dsimp only [State.perform]
    rw [h.facts.targetsOf, h.facts.nodes, h.facts.canon, h.facts.canonWrite, h.facts.locationsOf]
    exact h.writeThrough _ _ _ _ _ _
  | branch c truth site => exact h.branch _ _ _
  | arm x arms k site => exact h.arm _ _ _ _
  | atomic root ver ty site => exact h.atomicEntry _ _ _ _
  | binder x upper inside site => exact h.binderEdge _ _ _ _
  | leave root => exact h.leave _

theorem applyAll (h : Differ N s t) (acts : List (Act σ)) : Differ N (s.applyAll acts) (t.applyAll acts) := by
  unfold State.applyAll
  exact foldl (fun _ _ a h => h.perform a) acts h

end Differ

namespace FactsDiffer

variable {s t : State σ}

/-- Of the names of every fact nothing more is said. -/
theorem all (h : FactsDiffer s t) : Differ (fun _ => True) s t := ⟨h, fun _ off => absurd trivial off⟩

/-- **A step takes states that differ in such facts to such states.** -/
theorem perform (h : FactsDiffer s t) (act : Act σ) : FactsDiffer (s.perform act) (t.perform act) :=
  (h.all.perform act).facts

theorem applyAll (h : FactsDiffer s t) (acts : List (Act σ)) : FactsDiffer (s.applyAll acts) (t.applyAll acts) :=
  (h.all.applyAll acts).facts

theorem actsFormed (h : FactsDiffer s t) (acts : List (Act σ)) : t.actsFormed acts = s.actsFormed acts := by
  induction acts generalizing s t with
  | nil => rfl
  | cons act acts ih =>
    unfold State.actsFormed
    rw [h.formedIn, ih (h.perform act)]

end FactsDiffer

end StateProof
end Kernel
