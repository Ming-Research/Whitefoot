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
nodes, roots, names and aliases of `s`, and every fact of `s`, and that each
further fact is named as an operation's, at a program point (`RowFactId`). No
ordinary step gives a fact such a name.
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

/-- The facts `G` are those of `F` and others, each named as a fact of an
operation at a program point, under a condition made of choices that conditions
of `F` name. -/
structure Beside (F G : List Fact) : Prop where
  kept : ∀ f ∈ F, f ∈ G
  ids : ∀ f ∈ G, (∃ g ∈ F, g.id = f.id) ∨ Pointed f.id ∧ RowFactId f.id
  conds : ∀ f ∈ G, ∀ a ∈ f.cond, ∃ g ∈ F, a ∈ g.cond

namespace Beside

variable {F G H : List Fact}

theorem refl (F : List Fact) : Beside F F :=
  ⟨fun _ h => h, fun f h => .inl ⟨f, h, rfl⟩, fun f h _ mem => ⟨f, h, mem⟩⟩

theorem trans (h : Beside F G) (h' : Beside G H) : Beside F H := by
  refine ⟨fun f mem => h'.kept f (h.kept f mem), fun f mem => ?_, fun f mem a here => ?_⟩
  · rcases h'.ids f mem with ⟨g, among, eq⟩ | new
    · rw [← eq]
      exact h.ids g among
    · exact .inr new
  · obtain ⟨g, among, there⟩ := h'.conds f mem a here
    exact h.conds g among a there

/-- A name that begins with no program point names a fact of both or of neither. -/
theorem worded (h : Beside F G) (y : String) (word : Worded y) : y ∈ G.map (·.id) ↔ y ∈ F.map (·.id) := by
  constructor
  · intro mem
    obtain ⟨f, there, rfl⟩ := List.mem_map.1 mem
    rcases h.ids f there with ⟨g, among, eq⟩ | ⟨point, _⟩
    · exact List.mem_map.2 ⟨g, among, eq⟩
    · exact absurd word point.not_worded
  · intro mem
    obtain ⟨f, there, rfl⟩ := List.mem_map.1 mem
    exact List.mem_map.2 ⟨f, h.kept f there, rfl⟩

theorem both (h : Beside F G) (e : Fact) : Beside (F ++ [e]) (G ++ [e]) := by
  refine ⟨fun f mem => ?_, fun f mem => ?_, fun f mem a here => ?_⟩
  · rcases List.mem_append.1 mem with mem | mem
    · exact List.mem_append_left _ (h.kept f mem)
    · exact List.mem_append_right _ mem
  · rcases List.mem_append.1 mem with mem | mem
    · rcases h.ids f mem with ⟨g, among, eq⟩ | new
      · exact .inl ⟨g, List.mem_append_left _ among, eq⟩
      · exact .inr new
    · exact .inl ⟨f, List.mem_append_right _ mem, rfl⟩
  · rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨g, among, there⟩ := h.conds f mem a here
      exact ⟨g, List.mem_append_left _ among, there⟩
    · exact ⟨f, List.mem_append_right _ mem, here⟩

theorem right (h : Beside F G) {e : Fact} (point : Pointed e.id) (row : RowFactId e.id)
    (own : ∀ a ∈ e.cond, ∃ g ∈ F, a ∈ g.cond) : Beside F (G ++ [e]) := by
  refine ⟨fun f mem => List.mem_append_left _ (h.kept f mem), fun f mem => ?_, fun f mem => ?_⟩
  · rcases List.mem_append.1 mem with mem | mem
    · exact h.ids f mem
    · obtain rfl := List.mem_singleton.1 mem
      exact .inr ⟨point, row⟩
  · rcases List.mem_append.1 mem with mem | mem
    · exact h.conds f mem
    · obtain rfl := List.mem_singleton.1 mem
      exact own

end Beside

/-- `t` is `s` with further facts beside its own, as an operation's are. -/
def FactsDiffer (s t : State σ) : Prop :=
  (∃ F, t = { s with facts := F }) ∧ Beside s.facts t.facts

namespace FactsDiffer

variable {s t : State σ}

theorem refl (s : State σ) : FactsDiffer s s := ⟨⟨s.facts, rfl⟩, .refl _⟩

theorem trans {u : State σ} (h : FactsDiffer s t) (h' : FactsDiffer t u) : FactsDiffer s u := by
  refine ⟨?_, h.2.trans h'.2⟩
  obtain ⟨⟨F, rfl⟩, _⟩ := h
  obtain ⟨⟨G, rfl⟩, _⟩ := h'
  exact ⟨G, rfl⟩

/-- A change of both that leaves their facts. -/
theorem change (h : FactsDiffer s t) {s' t' : State σ} (shape : ∃ F, t' = { s' with facts := F })
    (left : s'.facts = s.facts) (right : t'.facts = t.facts) : FactsDiffer s' t' :=
  ⟨shape, by rw [left, right]; exact h.2⟩

theorem addFact (h : FactsDiffer s t) (id : String) (c : Cond) (f : Stated) (src : FactSource)
    (route : Option (String × String)) (plain : ¬ RowFactId id) :
    FactsDiffer (s.addFact id c f src route) (t.addFact id c f src route) := by
  have beside := h.2
  obtain ⟨⟨F, rfl⟩, _⟩ := h
  unfold State.addFact
  cases present : s.facts.any (·.id == id) with
  | true =>
    obtain ⟨g, mem, eq⟩ := List.any_eq_true.1 present
    have also : F.any (·.id == id) = true := List.any_eq_true.2 ⟨g, beside.kept g mem, eq⟩
    rw [ite_eq_left rfl, ite_eq_left also]
    exact ⟨⟨F, rfl⟩, beside⟩
  | false =>
    have also : F.any (·.id == id) = false := by
      refine List.any_eq_false.2 fun g mem same => ?_
      have same : g.id = id := beq_iff_eq.1 same
      rcases beside.ids g mem with ⟨k, among, eq⟩ | ⟨_, row⟩
      · exact List.any_eq_false.1 present k among (beq_iff_eq.2 (eq.trans same))
      · exact plain (same ▸ row)
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right (by rw [also]; exact Bool.false_ne_true)]
    exact ⟨⟨_, rfl⟩, beside.both _⟩

/-- A fact of the second alone, named as one of an operation. -/
theorem addRight (h : FactsDiffer s t) {id : String} (point : Pointed id) (row : RowFactId id) (c : Cond)
    (f : Stated) (src : FactSource) (own : ∀ a ∈ c, ∃ g ∈ s.facts, a ∈ g.cond)
    (route : Option (String × String) := none) : FactsDiffer s (t.addFact id c f src route) := by
  have beside := h.2
  obtain ⟨⟨F, rfl⟩, _⟩ := h
  unfold State.addFact
  split
  · exact ⟨⟨F, rfl⟩, beside⟩
  · exact ⟨⟨_, rfl⟩, beside.right (e := { id, cond := c, stated := f, source := src, route }) point row own⟩

theorem foldl {α : Type} {f : State σ → α → State σ}
    (step : ∀ (s t : State σ) (a : α), FactsDiffer s t → FactsDiffer (f s a) (f t a)) :
    ∀ (l : List α) {s t : State σ}, FactsDiffer s t → FactsDiffer (l.foldl f s) (l.foldl f t)
  | [], _, _, h => h
  | a :: l, _, _, h => foldl step l (step _ _ a h)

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
  unfold State.refReadAt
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
  simp only [List.mem_append, h.2.worded y worded]

/-! ### Changes of both -/

theorem addNode (h : FactsDiffer s t) (name : String) (k : NodeKind) (ty : σ.Ty) :
    FactsDiffer (s.addNode name k ty) (t.addNode name k ty) := by
  unfold State.addNode
  rw [h.has]
  split
  · exact h
  · exact h.change (by obtain ⟨⟨F, rfl⟩, _⟩ := h; exact ⟨F, rfl⟩) rfl rfl

theorem alias (h : FactsDiffer s t) (name x : String) : FactsDiffer (s.alias name x) (t.alias name x) := by
  unfold State.alias
  rw [h.has, h.canon]
  split
  · exact h
  · exact h.change (by obtain ⟨⟨F, rfl⟩, _⟩ := h; exact ⟨F, rfl⟩) rfl rfl

theorem setRoot (h : FactsDiffer s t) (r ver : String) : FactsDiffer (s.setRoot r ver) (t.setRoot r ver) :=
  h.change (by obtain ⟨⟨F, rfl⟩, _⟩ := h; exact ⟨F, rfl⟩) rfl rfl

theorem withNames (h : FactsDiffer s t) (names : List (String × String)) :
    FactsDiffer { s with names } { t with names } :=
  h.change (by obtain ⟨⟨F, rfl⟩, _⟩ := h; exact ⟨F, rfl⟩) rfl rfl

theorem addTypeFacts (h : FactsDiffer s t) (site value : String) (ty : σ.Ty) :
    FactsDiffer (s.addTypeFacts site value ty) (t.addTypeFacts site value ty) := by
  unfold State.addTypeFacts
  refine foldl (fun s t a h => ?_) _ h
  obtain ⟨f, i⟩ := a
  exact h.addFact _ _ _ _ _ (plain_type _ _)

theorem addValue (h : FactsDiffer s t) (name : String) (v : SVal) (ty : σ.Ty) :
    FactsDiffer (s.addValue name v ty) (t.addValue name v ty) := by
  unfold State.addValue
  rw [h.has]
  split
  · exact h
  · exact (h.addNode _ _ _).addTypeFacts _ _ _

theorem readVer (h : FactsDiffer s t) (name ver : String) (path : SPath) :
    FactsDiffer (s.readVer name ver path) (t.readVer name ver path) := by
  unfold State.readVer
  dsimp only
  rw [h.canon, h.tyOf, h.nodes, h.olderRead]
  repeat' split
  all_goals first
    | exact h
    | exact (h.alias _ _).addTypeFacts _ _ _
    | exact h.addValue _ _ _
    | (simp_all; done)

theorem addSame (h : FactsDiffer s t) (name : String) (sv : SVal) (ty : σ.Ty) :
    FactsDiffer (s.addSame name sv ty) (t.addSame name sv ty) := by
  unfold State.addSame
  rw [h.nodes]
  repeat' split
  all_goals first
    | exact (h.alias _ _).addTypeFacts _ _ _
    | exact h.addValue _ _ _
    | (simp_all; done)

theorem readInto (h : FactsDiffer s t) (name root : String) (path : SPath) :
    FactsDiffer (s.readInto name root path) (t.readInto name root path) := by
  unfold State.readInto
  rw [h.rootVer, h.projectionOf, h.tyOf, h.rangeSource, h.canon]
  repeat' split
  all_goals first
    | exact h
    | exact h.readVer _ _ _
    | exact h.addValue _ _ _
    | (simp_all; done)

theorem applyRow (h : FactsDiffer s t) (name r : String) (args : List String) (ty : σ.Ty) :
    FactsDiffer (s.applyRow name r args ty) (t.applyRow name r args ty) := by
  unfold State.applyRow
  dsimp only
  rw [h.canon, h.nodes]
  have made := h.addValue name (.row r (args.map s.canon)) ty
  rw [made.termOf]
  repeat' split
  all_goals first
    | exact h.alias _ _
    | (refine foldl (fun s t a h => ?_) _ made
       obtain ⟨f, i⟩ := a
       exact h.addFact _ _ _ _ _ (plain_row _ _))
    | (simp_all; done)

theorem measureRead (h : FactsDiffer s t) (name x m : String) (linked : Bool) :
    FactsDiffer (s.measureRead name x m linked) (t.measureRead name x m linked) := by
  unfold State.measureRead
  dsimp only
  rw [h.canon, h.tyOf]
  repeat' split
  all_goals first
    | exact h
    | (refine foldl (fun s t a h => ?_) _ (h.addValue _ _ _)
       obtain ⟨f, i⟩ := a
       exact h.addFact _ _ _ _ _ (plain_measure _ _))
    | (simp_all; done)

theorem measureOf (h : FactsDiffer s t) (name x m : String) :
    FactsDiffer (s.measureOf name x m) (t.measureOf name x m) := by
  unfold State.measureOf
  dsimp only
  rw [h.canon, h.tyOf, (h.addSame name (.measure (s.canon x) m) (σ.int 64 false)).canon]
  repeat' split
  all_goals first
    | exact h
    | (refine foldl (fun s t a h => ?_) _ (h.addSame _ _ _)
       obtain ⟨f, i⟩ := a
       exact h.addFact _ _ _ _ _ (plain_measure _ _))
    | (simp_all; done)

theorem constRoot (h : FactsDiffer s t) (c : String) : FactsDiffer (s.constRoot c) (t.constRoot c) := by
  unfold State.constRoot
  dsimp only
  rw [h.rootVer]
  repeat' split
  all_goals first
    | exact h
    | exact (h.addNode _ _ _).setRoot _ _
    | (simp_all; done)

theorem constRead (h : FactsDiffer s t) (name c : String) :
    FactsDiffer (s.constRead name c) (t.constRead name c) := by
  have read := (h.constRoot c).readInto name (State.constRootName c) []
  unfold State.constRead
  dsimp only
  rw [read.canon]
  repeat' split
  all_goals first
    | exact (read.addFact _ _ _ _ _ (plain_least _)).addFact _ _ _ _ _ (plain_most _)
    | exact read
    | (simp_all; done)

theorem readPlace (h : FactsDiffer s t) (name root : String) (path : SPath) :
    FactsDiffer (s.readPlace name root path) (t.readPlace name root path) := by
  unfold State.readPlace
  rw [h.versionRead, h.rootVer, h.tyOf]
  repeat' split
  all_goals first
    | exact h.readInto _ _ _
    | exact h.addValue _ _ _
    | exact h
    | (simp_all; done)

theorem readMeasured (h : FactsDiffer s t) (name root : String) (path : SPath) (m : String) :
    FactsDiffer (s.readMeasured name root path m) (t.readMeasured name root path m) := by
  unfold State.readMeasured
  dsimp only
  rw [h.versionRead, h.measureKnown, h.rootVer, h.tyOf, h.projectionOf, h.rangeSource, h.canon, h.nodes]
  repeat' split
  all_goals first
    | exact h.readPlace _ _ _
    | exact h
    | exact h.alias _ _
    | exact h.addNode _ _ _
    | (simp_all; done)

theorem readThrough (h : FactsDiffer s t) (name ref : String) (path : SPath) :
    FactsDiffer (s.readThrough name ref path) (t.readThrough name ref path) := by
  unfold State.readThrough
  dsimp only [Id.run, pure, bind]
  rw [h.refReads, h.nodes]
  repeat' split
  all_goals first
    | exact h
    | exact h.readVer _ _ _
    | exact (h.alias _ _).addTypeFacts _ _ _
    | exact h.addValue _ _ _
    | (simp_all; done)

theorem readMeasuredThrough (h : FactsDiffer s t) (name ref : String) (path : SPath) (m : String) :
    FactsDiffer (s.readMeasuredThrough name ref path m) (t.readMeasuredThrough name ref path m) := by
  unfold State.readMeasuredThrough
  rw [h.refReads, h.nodes]
  repeat' split
  all_goals first
    | exact h.readThrough _ _ _
    | exact h
    | exact h.alias _ _
    | exact h.addNode _ _ _
    | (simp_all; done)

theorem measuredName (h : FactsDiffer s t) (name : String) : t.measuredName name = s.measuredName name :=
  h.unused (worded_measured name) [name]

theorem formationTarget (h : FactsDiffer s t) (name : String) :
    t.formationTarget name = s.formationTarget name :=
  h.unused (worded_target name) [name]

/-- The extent a formation states of the place it selects. -/
theorem extent (h : FactsDiffer s t) (name selected root : String) (path : SPath) (e : Term) (id : String)
    (plain : ¬ RowFactId id) :
    FactsDiffer
      (((s.readPlace selected root path).measureRead
        ((s.readPlace selected root path).unused ("length " ++ name)) selected "len").addFact id []
          (.rel (.cmp .eq (.name ((s.readPlace selected root path).unused ("length " ++ name))) e)) .formation)
      (((t.readPlace selected root path).measureRead
        ((t.readPlace selected root path).unused ("length " ++ name)) selected "len").addFact id []
          (.rel (.cmp .eq (.name ((t.readPlace selected root path).unused ("length " ++ name))) e)) .formation) := by
  have read := h.readPlace selected root path
  rw [read.unused (worded_length name) []]
  exact (read.measureRead _ _ _ _).addFact _ _ _ _ _ plain

theorem formRef (h : FactsDiffer s t) (name root : String) (path : SPath) (ty : σ.Ty) (e : Option Term) :
    FactsDiffer (s.formRef name root path ty e) (t.formRef name root path ty e) := by
  unfold State.formRef
  dsimp only
  rw [h.rootVer, h.canon, h.projectionOf, h.formationTarget]
  repeat' split
  all_goals first
    | exact (h.addValue _ _ _).extent name _ root path _ _ (plain_formation _)
    | exact h.addValue _ _ _
    | exact h
    | (simp_all; done)

theorem formRange (h : FactsDiffer s t) (name length root : String) (path : SPath) (ty : σ.Ty)
    (selector : Capture) (e : Term) :
    FactsDiffer (s.formRange name length root path ty selector e)
      (t.formRange name length root path ty selector e) := by
  unfold State.formRange
  dsimp only
  rw [h.rootVer, h.canon, h.projectionOf]
  repeat' split
  all_goals first
    | exact h
    | exact ((h.addValue _ _ _).addValue _ _ _).addFact _ _ _ _ _ (plain_formation _)
    | (simp_all; done)

theorem slice (h : FactsDiffer s t) (name length ref : String) (mode : RangeMode) (lo hi : String) (ty : σ.Ty)
    (e : Term) : FactsDiffer (s.slice name length ref mode lo hi ty e) (t.slice name length ref mode lo hi ty e) := by
  unfold State.slice
  dsimp only
  rw [h.targetsOf, h.nodes, h.sliceTarget, h.canon]
  exact ((h.addValue _ _ _).addValue _ _ _).addFact _ _ _ _ _ (plain_formation _)

theorem selectEntries (h : FactsDiffer s t) (name length map set : String) (ty : σ.Ty) (e : Term) :
    FactsDiffer (s.selectEntries name length map set ty e) (t.selectEntries name length map set ty e) := by
  unfold State.selectEntries
  dsimp only
  rw [h.targetsOf, h.nodes, h.entriesTarget, h.canon]
  exact ((h.addValue _ _ _).addValue _ _ _).addFact _ _ _ _ _ (plain_formation _)

theorem refPart (h : FactsDiffer s t) (name ref : String) (path : SPath) (ty : σ.Ty) :
    FactsDiffer (s.refPart name ref path ty) (t.refPart name ref path ty) := by
  unfold State.refPart
  dsimp only
  rw [h.targetsOf, h.nodes, h.partTarget, h.canon]
  exact h.addValue _ _ _

theorem declare (h : FactsDiffer s t) (x root v ver : String) :
    FactsDiffer (s.declare x root v ver) (t.declare x root v ver) := by
  unfold State.declare
  dsimp only
  rw [h.canon, h.tyOf, h.names]
  cases s.tyOf (s.canon v) with
  | none => exact h
  | some ty =>
    exact ((h.addNode ver (.ver (.value (s.canon v))) ty).setRoot root ver).withNames ((x, root) :: s.names)

theorem write (h : FactsDiffer s t) (root : String) (place : SPath) (w : WriteKind) (ver : String) :
    FactsDiffer (s.write root place w ver) (t.write root place w ver) := by
  unfold State.write
  dsimp only
  rw [h.rootVer, h.tyOf, h.writeVersion]
  repeat' split
  all_goals first
    | exact h
    | exact (h.addNode _ _ _).setRoot _ _
    | (simp_all; done)

theorem writeThrough (h : FactsDiffer s t) (ref : String) (targets : List RefTarget) (place : SPath)
    (w : WriteKind) (ver : String) (region : State.ThroughSource) :
    FactsDiffer (s.writeThrough ref targets place w ver region) (t.writeThrough ref targets place w ver region) := by
  unfold State.writeThrough
  refine foldl (fun s t a h => ?_) _ h
  obtain ⟨target, i⟩ := a
  dsimp only
  rw [h.rootVer, h.tyOf, h.writeSource, h.writeVersion]
  repeat' split
  all_goals first
    | exact h
    | exact ((h.addNode _ _ _).addNode _ _ _).setRoot _ _
    | (simp_all; done)

theorem branch (h : FactsDiffer s t) (c : String) (truth : Bool) (site : String)
    (plain : ¬ RowFactId site) :
    FactsDiffer (s.branch c truth site) (t.branch c truth site) := by
  unfold State.branch
  dsimp only
  rw [h.nodes, h.statedBy]
  exact h.addFact _ _ _ _ _ plain

theorem arm (h : FactsDiffer s t) (x : String) (arms : List ArmPattern) (k : Nat) (site : String)
    (plain : ¬ RowFactId site) :
    FactsDiffer (s.arm x arms k site) (t.arm x arms k site) := by
  unfold State.arm
  dsimp only
  rw [h.canon]
  generalize arms[k]? = found
  rcases found with _ | (v | e | _)
  · exact h
  · exact h.addFact _ _ _ _ _ plain
  · exact h.addFact _ _ _ _ _ plain
  · refine foldl (fun s t a h => ?_) _ h
    obtain ⟨p, i⟩ := a
    cases p with
    | variant v => exact h.addFact _ _ _ _ _ (plain_case _ _)
    | literal e => exact h.addFact _ _ _ _ _ (plain_case _ _)
    | other => exact h

theorem addRead (h : FactsDiffer s t) (id : String) (c : Cond) (f : Stated) (src : FactSource)
    (route : Option (String × String)) (plain : ¬ RowFactId id) :
    FactsDiffer (s.addRead id c f src route) (t.addRead id c f src route) := by
  unfold State.addRead
  rw [h.readsValues, h.isVal]
  split
  · exact h.addFact _ _ _ _ _ plain
  · exact h

theorem leave (h : FactsDiffer s t) (root : String) : FactsDiffer (s.leave root) (t.leave root) :=
  h.change (by obtain ⟨⟨F, rfl⟩, _⟩ := h; exact ⟨F, rfl⟩) rfl rfl

theorem forget (h : FactsDiffer s t) (root : String) :
    FactsDiffer { s with known := s.known.filter (·.1 != root) }
      { t with known := t.known.filter (·.1 != root) } :=
  h.change (by obtain ⟨⟨F, rfl⟩, _⟩ := h; exact ⟨F, rfl⟩) rfl rfl

theorem atomicEntry (h : FactsDiffer s t) (root ver : String) (ty : σ.Ty) (site : String) :
    FactsDiffer (s.atomicEntry root ver ty site) (t.atomicEntry root ver ty site) := by
  have read := (((h.addNode ver (.ver .base) ty).setRoot root ver).forget root).readInto
    (versionReadName ver []) root []
  unfold State.atomicEntry
  dsimp only
  rw [read.canon]
  refine foldl (fun s t a h => ?_) _ read
  obtain ⟨c, i⟩ := a
  dsimp only
  repeat' split
  all_goals first
    | exact h.addRead _ _ _ _ _ (plain_invariant _ _)
    | exact h
    | (simp_all; done)

/-! ### A counted binder's edge -/

theorem readKey (h : FactsDiffer s t) (ver : String) (p : SPath) : t.readKey ver p = s.readKey ver p := by
  unfold State.readKey
  dsimp only
  rw [h.canon, h.aliases]
  split
  · exact h.unused (worded_read _) []
  · rfl

end FactsDiffer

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

namespace FactsDiffer

variable {s t : State σ}

/-- Two walks over names that ask for no referent. -/
def Walks (a b : State σ × ReadMap) : Prop :=
  FactsDiffer a.1 b.1 ∧ b.2.name = a.2.name ∧ Unasked a.2 ∧ Unasked b.2

theorem nameStep (ev : String → Option String) {a b : State σ × ReadMap} (h : Walks a b) (x : String) :
    Walks (Extend.nameStep ev a x) (Extend.nameStep ev b x) := by
  obtain ⟨s, m⟩ := a
  obtain ⟨t, n⟩ := b
  obtain ⟨h, names, left, right⟩ := h
  dsimp only at h names left right
  by_cases found : ∃ r ver, s.names.lookup x = some r ∧ s.rootVer r = some ver ∧ s.isVer ver = true
  · obtain ⟨r, ver, named, at_, version⟩ := found
    have one := nameStep_unasked ev left named at_ version
    have two := nameStep_unasked ev (st := t) right (by rw [h.names]; exact named) (by rw [h.rootVer]; exact at_)
      (by rw [h.isVer]; exact version)
    have read := h.readInto (s.readKey ver []) r []
    refine ⟨?_, ?_, one.2.1, two.2.1⟩
    · rw [one.1, two.1, h.readKey]
      exact read
    · rw [one.2.2, two.2.2, h.readKey, read.canon, names]
  · have none_ : ∀ r ver, s.names.lookup x = some r → s.rootVer r = some ver → s.isVer ver = false := by
      intro r ver named at_
      cases version : s.isVer ver with
      | false => rfl
      | true => exact absurd ⟨r, ver, named, at_, version⟩ found
    rw [nameStep_skip ev none_, nameStep_skip ev (st := t) (by rw [h.names, h.rootVer, h.isVer]; exact none_)]
    exact ⟨h, names, left, right⟩

theorem valuesFor (h : FactsDiffer s t) (xs : List String) :
    Walks (s.valuesFor xs (fun _ => none) (some [])) (t.valuesFor xs (fun _ => none) (some [])) := by
  rw [Extend.valuesFor_eq, Extend.valuesFor_eq]
  have go : ∀ (l : List String) (a b : State σ × ReadMap), Walks a b →
      Walks (l.foldl (Extend.nameStep fun _ => none) a) (l.foldl (Extend.nameStep fun _ => none) b) := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons x l ih => exact fun a b h => ih _ _ (nameStep _ h x)
  exact go _ _ _ ⟨h, rfl, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩⟩

theorem binderEdge (h : FactsDiffer s t) (x upper : String) (inside : Bool) (site : String)
    (plain : ¬ RowFactId site) :
    FactsDiffer (s.binderEdge x upper inside site) (t.binderEdge x upper inside site) := by
  have walks := h.valuesFor [x, upper]
  unfold State.binderEdge
  generalize s.valuesFor [x, upper] (fun _ => none) (some []) = a at walks ⊢
  generalize t.valuesFor [x, upper] (fun _ => none) (some []) = b at walks ⊢
  obtain ⟨s', m⟩ := a
  obtain ⟨t', n⟩ := b
  obtain ⟨h, names, _⟩ := walks
  dsimp only at h names ⊢
  rw [names, h.termOf]
  repeat' split
  all_goals first
    | exact h.addFact _ _ _ _ _ plain
    | exact h
    | (simp_all; done)

/-! ## A step -/

/-- **A step takes states that differ in such facts to such states.** -/
theorem perform (h : FactsDiffer s t) (act : Act σ) (named : Operated act) :
    FactsDiffer (s.perform act) (t.perform act) := by
  cases act with
  | lit name w ty => exact h.addValue _ _ _
  | read name root path => exact h.readPlace _ _ _
  | readThrough name ref path => exact h.readThrough _ _ _
  | row name r args ty => exact h.applyRow _ _ _ _
  | construct name tag fields ty =>
    dsimp only [State.perform]
    rw [h.canon]
    exact h.addValue _ _ _
  | measureThrough name ref path m =>
    dsimp only [State.perform]
    rw [h.measuredName]
    exact (h.readMeasuredThrough _ _ _ _).measureOf _ _ _
  | measureAt name root path m =>
    dsimp only [State.perform]
    rw [h.measuredName]
    exact (h.readMeasured _ _ _ _).measureOf _ _ _
  | lengthOf name ref =>
    dsimp only [State.perform]
    rw [h.canon]
    exact h.addSame _ _ _
  | constant name c => exact h.constRead _ _
  | own name ty => exact h.addValue _ _ _
  | form name root path ty e => exact h.formRef _ _ _ _ _
  | formRange name len root path ty sel e =>
    dsimp only [State.perform]
    rw [h.canonTerm]
    exact h.formRange _ _ _ _ _ _ _
  | refPart name ref path ty => exact h.refPart _ _ _ _
  | slice name len ref mode lo hi ty e =>
    dsimp only [State.perform]
    rw [h.canonTerm]
    exact h.slice _ _ _ _ _ _ _ _
  | entries name len map set ty e =>
    dsimp only [State.perform]
    rw [h.canonTerm]
    exact h.selectEntries _ _ _ _ _ _
  | declare x root v ver => exact h.declare _ _ _ _
  | write root place w ver =>
    dsimp only [State.perform]
    rw [h.canon, h.canonWrite]
    exact h.write _ _ _ _
  | through ref place w ver =>
    dsimp only [State.perform]
    rw [h.targetsOf, h.nodes, h.canon, h.canonWrite, h.locationsOf]
    exact h.writeThrough _ _ _ _ _ _
  | branch c truth site => exact h.branch _ _ _ named
  | arm x arms k site => exact h.arm _ _ _ _ named
  | atomic root ver ty site => exact h.atomicEntry _ _ _ _
  | binder x upper inside site => exact h.binderEdge _ _ _ _ named
  | leave root => exact h.leave _

theorem applyAll (h : FactsDiffer s t) (acts : List (Act σ)) (named : ∀ act ∈ acts, Operated act) :
    FactsDiffer (s.applyAll acts) (t.applyAll acts) := by
  induction acts generalizing s t with
  | nil => exact h
  | cons act acts ih =>
    exact ih (h.perform act (named act List.mem_cons_self)) fun a mem => named a (List.mem_cons_of_mem _ mem)

/-- **An act is formed in the one exactly where it is in the other.** -/
theorem formedIn (h : FactsDiffer s t) (act : Act σ) : act.formedIn t = act.formedIn s := by
  have targets := h.targetsOf
  have places := h.placesKnown
  have reads := h.refReads
  obtain ⟨⟨F, rfl⟩, _⟩ := h
  cases act <;> simp only [Act.formedIn, targets, places, reads] <;> rfl

theorem actsFormed (h : FactsDiffer s t) (acts : List (Act σ)) (named : ∀ act ∈ acts, Operated act) :
    t.actsFormed acts = s.actsFormed acts := by
  induction acts generalizing s t with
  | nil => rfl
  | cons act acts ih =>
    unfold State.actsFormed
    rw [h.formedIn, ih (h.perform act (named act List.mem_cons_self)) fun a mem => named a (List.mem_cons_of_mem _ mem)]

end FactsDiffer

end StateProof
end Kernel
