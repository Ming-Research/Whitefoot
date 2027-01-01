module

import all Init.Data.ToString.Extra
public import Whitefoot.StateProof.AddedFacts

/-!
# The names of the facts a site's walk adds [OP-17, STATE-2]

The facts that an operation's row states of its result are numbered under the
names `… :result` and `… :application`. What stands before the number of a name
(`stem`) tells them from the facts that a counted binder's edge, an arm and the
opening of an atomic statement state (`Tabled`, `perform_plainly`). So where
two states differ in such facts alone, what one of those steps newly states in
the one it newly states in the other (`Differ.news`).
-/

@[expose] public section


namespace Kernel
namespace StateProof

/-! ## The stem of a name -/

/-- The last character of a name before the digits it ends with. -/
def stem (x : String) : Option Char := (x.toList.reverse.dropWhile Char.isDigit).head?

private theorem digits_dropped : ∀ (l r : List Char), (∀ c ∈ l, c.isDigit = true) →
    (l ++ r).dropWhile Char.isDigit = r.dropWhile Char.isDigit
  | [], _, _ => rfl
  | c :: l, r, h => by
    rw [List.cons_append, List.dropWhile_cons, h c List.mem_cons_self, ite_eq_left rfl]
    exact digits_dropped l r fun d mem => h d (List.mem_cons_of_mem _ mem)

theorem stem_number (x : String) (i : Nat) : stem (x ++ toString i) = stem x := by
  unfold stem
  rw [String.toList_append, List.reverse_append, digits_dropped]
  intro c mem
  have mem : c ∈ i.repr.toList := List.mem_reverse.1 mem
  rw [Nat.toList_repr] at mem
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem

theorem stem_word (x w : String) {c : Char} (last : w.toList.reverse.head? = some c) (no : c.isDigit = false) :
    stem (x ++ w) = some c := by
  obtain ⟨cs, eq⟩ := List.head?_eq_some_iff.1 last
  unfold stem
  rw [String.toList_append, List.reverse_append, eq, List.cons_append, List.dropWhile_cons, no]
  rfl

/-- A name such as a fact of an operation's row has. -/
def Tabled (id : String) : Prop := stem id = some 't' ∨ stem id = some 'n'

theorem untabled {id : String} {c : Char} (h : stem id = some c) (one : c ≠ 't') (two : c ≠ 'n') : ¬ Tabled id := by
  rintro (same | same)
  · rw [h] at same
    exact one (Option.some.inj same)
  · rw [h] at same
    exact two (Option.some.inj same)

theorem tabled_result (name : String) (i : Nat) : Tabled s!"{name}:result{i}" :=
  .inl ((stem_number (name ++ ":result") i).trans (stem_word name ":result" (c := 't') (by decide) (by decide)))

theorem tabled_application (name : String) (i : Nat) : Tabled s!"{name}:application{i}" :=
  .inr ((stem_number (name ++ ":application") i).trans (stem_word name ":application" (c := 'n') (by decide) (by decide)))

theorem untabled_type (site : String) (i : Nat) : ¬ Tabled s!"{site}:type{i}" :=
  untabled ((stem_number (site ++ ":type") i).trans (stem_word site ":type" (c := 'e') (by decide) (by decide)))
    (by decide) (by decide)

theorem untabled_part (site : String) (i : Nat) : ¬ Tabled s!"{site}:{i}" :=
  untabled ((stem_number (site ++ ":") i).trans (stem_word site ":" (c := ':') (by decide) (by decide))) (by decide) (by decide)

theorem untabled_invariant (site : String) (i : Nat) : ¬ Tabled s!"{site} invariant {i}" :=
  untabled ((stem_number (site ++ " invariant ") i).trans (stem_word site " invariant " (c := ' ') (by decide) (by decide)))
    (by decide) (by decide)

/-! ## Steps that state no such fact -/

variable {σ : StateSetting}

/-- The facts of the second state that the first lacks have other names. -/
def Plainly (s t : State σ) : Prop := ∀ f ∈ t.facts, f ∈ s.facts ∨ ¬ Tabled f.id

namespace Plainly

theorem refl (s : State σ) : Plainly s s := fun _ mem => .inl mem

theorem same {s t : State σ} (h : t.facts = s.facts) : Plainly s t := fun f mem => .inl (by rw [← h]; exact mem)

theorem trans {s t u : State σ} (h : Plainly s t) (h' : Plainly t u) : Plainly s u := fun f mem =>
  (h' f mem).elim (h f) .inr

theorem addFact (s : State σ) {id : String} (no : ¬ Tabled id) (c : Cond) (f : Stated) (src : FactSource)
    (route : Option (String × String) := none) : Plainly s (s.addFact id c f src route) := by
  intro g mem
  rcases (mem_addFact s id c f src route g).1 mem with old | ⟨eq, _⟩
  · exact .inl old
  · rw [eq]
    exact .inr no

theorem addRead (s : State σ) {id : String} (no : ¬ Tabled id) (c : Cond) (f : Stated) (src : FactSource)
    (route : Option (String × String) := none) : Plainly s (s.addRead id c f src route) := by
  unfold State.addRead
  split
  · exact addFact s no c f src route
  · exact refl s

theorem foldl {α : Type} (g : State σ → α → State σ) :
    ∀ (l : List α), (∀ s, ∀ x ∈ l, Plainly s (g s x)) → ∀ s, Plainly s (l.foldl g s)
  | [], _, s => refl s
  | x :: l, each, s => (each s x List.mem_cons_self).trans
      (foldl g l (fun s y mem => each s y (List.mem_cons_of_mem _ mem)) (g s x))

theorem addNode (s : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) : Plainly s (s.addNode name k ty) := by
  unfold State.addNode
  split
  · exact refl s
  · exact same rfl

theorem alias (s : State σ) (name x : String) : Plainly s (s.alias name x) := by
  unfold State.alias
  split
  · exact refl s
  · exact same rfl

theorem addTypeFacts (s : State σ) (site value : String) (ty : σ.Ty) : Plainly s (s.addTypeFacts site value ty) := by
  unfold State.addTypeFacts
  refine foldl _ _ (fun s x _ => ?_) s
  obtain ⟨f, i⟩ := x
  exact addFact s (untabled_type site i) _ _ _ _

theorem addValue (s : State σ) (name : String) (v : SVal) (ty : σ.Ty) : Plainly s (s.addValue name v ty) := by
  unfold State.addValue
  split
  · exact refl s
  · exact (addNode _ _ _ _).trans (addTypeFacts _ _ _ _)

theorem readVer (s : State σ) (name ver : String) (path : SPath) : Plainly s (s.readVer name ver path) := by
  unfold State.readVer
  dsimp only
  repeat' split
  all_goals first
    | exact refl s
    | exact (alias _ _ _).trans (addTypeFacts _ _ _ _)
    | exact addValue _ _ _ _

theorem readInto (s : State σ) (name root : String) (path : SPath) : Plainly s (s.readInto name root path) := by
  unfold State.readInto
  repeat' split
  all_goals first
    | exact refl s
    | exact readVer _ _ _ _
    | exact addValue _ _ _ _

private theorem nameStep (ev : String → Option String) {a : State σ × ReadMap} (none_ : Unasked a.2) (x : String) :
    Plainly a.1 (Extend.nameStep ev a x).1 ∧ Unasked (Extend.nameStep ev a x).2 := by
  obtain ⟨s, m⟩ := a
  by_cases found : ∃ r ver, s.names.lookup x = some r ∧ s.rootVer r = some ver ∧ s.isVer ver = true
  · obtain ⟨r, ver, named, at_, version⟩ := found
    have one := nameStep_unasked ev none_ named at_ version
    refine ⟨?_, one.2.1⟩
    rw [one.1]
    exact readInto _ _ _ _
  · have skip : ∀ r ver, s.names.lookup x = some r → s.rootVer r = some ver → s.isVer ver = false := by
      intro r ver named at_
      cases version : s.isVer ver with
      | false => rfl
      | true => exact absurd ⟨r, ver, named, at_, version⟩ found
    rw [nameStep_skip ev skip]
    exact ⟨refl s, none_⟩

private theorem valuesFor (s : State σ) (xs : List String) :
    Plainly s (s.valuesFor xs (fun _ => none) (some [])).1 := by
  rw [Extend.valuesFor_eq]
  have go : ∀ (l : List String) (a : State σ × ReadMap), Unasked a.2 →
      Plainly a.1 (l.foldl (Extend.nameStep fun _ => none) a).1 := by
    intro l
    induction l with
    | nil => exact fun a _ => refl a.1
    | cons x l ih => exact fun a none_ => (nameStep _ none_ x).1.trans (ih _ (nameStep _ none_ x).2)
  exact go _ _ ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem binderEdge (s : State σ) (x upper : String) (inside : Bool) {site : String} (no : ¬ Tabled site) :
    Plainly s (s.binderEdge x upper inside site) := by
  have read := valuesFor s [x, upper]
  unfold State.binderEdge
  generalize s.valuesFor [x, upper] (fun _ => none) (some []) = a at read ⊢
  obtain ⟨t, m⟩ := a
  dsimp only at read ⊢
  repeat' split
  all_goals first
    | exact read.trans (addFact _ no _ _ _ _)
    | exact read

theorem arm (s : State σ) (x : String) (arms : List ArmPattern) (k : Nat) {site : String} (no : ¬ Tabled site) :
    Plainly s (s.arm x arms k site) := by
  unfold State.arm
  dsimp only
  generalize arms[k]? = found
  rcases found with _ | (v | e | _)
  · exact refl s
  · exact addFact _ no _ _ _ _
  · exact addFact _ no _ _ _ _
  · refine foldl _ _ (fun s a _ => ?_) s
    obtain ⟨p, i⟩ := a
    cases p with
    | variant v => exact addFact _ (untabled_part site i) _ _ _ _
    | literal e => exact addFact _ (untabled_part site i) _ _ _ _
    | other => exact refl s

theorem atomicEntry (s : State σ) (root ver : String) (ty : σ.Ty) (site : String) :
    Plainly s (s.atomicEntry root ver ty site) := by
  have opened : Plainly s { (s.addNode ver (.ver .base) ty).setRoot root ver with
      known := ((s.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) } :=
    (addNode s ver (.ver .base) ty).trans (same rfl)
  unfold State.atomicEntry
  dsimp only
  refine (opened.trans (readInto _ _ _ _)).trans (foldl _ _ (fun t a _ => ?_) _)
  obtain ⟨c, i⟩ := a
  dsimp only
  split
  · exact addRead _ (untabled_invariant site i) _ _ _ _
  · exact refl t

end Plainly

/-- An act whose own facts are asked of a run, named as no row names its facts. -/
def PlainSite : Act σ → Prop
  | .arm _ _ _ site | .binder _ _ _ site => ¬ Tabled site
  | _ => True

/-- Whether a run is asked for the facts that the act states. -/
def statesFacts : Act σ → Bool
  | .arm .. | .binder .. | .atomic .. => true
  | _ => false

theorem perform_plainly (s : State σ) {act : Act σ} (site : PlainSite act) (here : statesFacts act = true) :
    Plainly s (s.perform act) := by
  cases act with
  | arm x arms k _ => exact .arm s x arms k site
  | binder x upper inside _ => exact .binderEdge s x upper inside site
  | atomic root ver ty id => exact .atomicEntry s root ver ty id
  | _ => cases here

/-- What such a step newly states in the one of two states it newly states in
the other, where they differ in facts of operations' rows alone. -/
theorem Differ.news {s t : State σ} (h : Differ Tabled s t) {act : Act σ} (site : PlainSite act)
    (here : statesFacts act = true) {f : Fact} (mem : f ∈ (t.perform act).facts)
    (new : t.facts.all (·.id != f.id) = true) :
    f ∈ (s.perform act).facts ∧ s.facts.all (·.id != f.id) = true := by
  have absent : f.id ∉ t.facts.map (·.id) := fun inside => by
    obtain ⟨g, old, eq⟩ := List.mem_map.1 inside
    exact bne_iff_ne.1 (List.all_eq_true.1 new g old) eq
  rcases perform_plainly t site here f mem with old | off
  · exact absurd (List.mem_map.2 ⟨f, old, rfl⟩) absent
  · refine ⟨((h.perform act).same f off).1 mem, List.all_eq_true.2 fun g old => bne_iff_ne.2 fun eq => ?_⟩
    exact absent ((h.ids off).2 (List.mem_map.2 ⟨g, old, eq⟩))

end StateProof
end Kernel
