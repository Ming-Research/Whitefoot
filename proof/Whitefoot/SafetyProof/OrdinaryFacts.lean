module

import all Init.Data.ToString.Extra
public import Whitefoot.StateProof.TabledNames

/-!
# An ordinary step keeps the facts and names none as an operation's [STATE-2]

A site's walk names the facts it adds beside an operation `… :result` and
`… :application`, with a number (`RowFactId`). An ordinary step keeps every fact
of the state it starts from, and no fact it adds has such a name
(`perform_ordinary`). So a fact of an ordinary state is one of a site's state
too, whatever facts the site has added there.
-/

@[expose] public section


namespace Kernel
namespace StateProof

/-! ## Names of the facts a site adds beside an operation -/

/-- A name read from its end, without the count it may end in. -/
def nameEnd (x : String) : List Char := x.toList.reverse.dropWhile Char.isDigit

/-- `:result` and `:application` read from their ends. -/
def resultEnd : List Char := ['t', 'l', 'u', 's', 'e', 'r', ':']
def applicationEnd : List Char := ['n', 'o', 'i', 't', 'a', 'c', 'i', 'l', 'p', 'p', 'a', ':']

/-- A name of the form a site gives a fact of an operation's row. -/
def RowFactId (x : String) : Prop := resultEnd <+: nameEnd x ∨ applicationEnd <+: nameEnd x

private theorem dropWhile_kept {p : Char → Bool} {c : Char} {cs : List Char} (r : List Char) :
    ∀ {l : List Char}, l.dropWhile p = c :: cs → (l ++ r).dropWhile p = c :: cs ++ r
  | [], h => by cases h
  | a :: l, h => by
    rw [List.cons_append]
    rw [List.dropWhile_cons] at h ⊢
    cases held : p a with
    | true =>
      rw [held] at h
      exact dropWhile_kept r h
    | false =>
      rw [held] at h
      have same : a :: l = c :: cs := h
      change a :: (l ++ r) = c :: cs ++ r
      rw [← List.cons_append, same]

private theorem dropWhile_passed {p : Char → Bool} (r : List Char) :
    ∀ (l : List Char), (∀ c ∈ l, p c = true) → (l ++ r).dropWhile p = r.dropWhile p
  | [], _ => rfl
  | a :: l, h => by
    rw [List.cons_append, List.dropWhile_cons, h a List.mem_cons_self]
    exact dropWhile_passed r l fun c mem => h c (List.mem_cons_of_mem _ mem)

theorem nameEnd_append (x : String) {w : String} {c : Char} {cs : List Char}
    (ends : w.toList.reverse.dropWhile Char.isDigit = c :: cs) : nameEnd (x ++ w) = c :: cs ++ x.toList.reverse := by
  unfold nameEnd
  rw [String.toList_append, List.reverse_append]
  exact dropWhile_kept _ ends

theorem nameEnd_count (x : String) (k : Nat) : nameEnd (x ++ toString k) = nameEnd x := by
  unfold nameEnd
  rw [String.toList_append, List.reverse_append]
  refine dropWhile_passed _ _ fun c mem => ?_
  have mem : c ∈ k.repr.toList := List.mem_reverse.1 mem
  rw [Nat.toList_repr] at mem
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem

/-- Two lists of characters differ at a place both have. -/
def differs : List Char → List Char → Bool
  | a :: as, b :: bs => a != b || differs as bs
  | _, _ => false

private theorem differs_apart : ∀ {xs ys : List Char} (zs : List Char), differs xs ys = true → ¬ xs <+: ys ++ zs
  | [], _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | a :: as, b :: bs, zs, h => by
    rintro ⟨t, eq⟩
    obtain ⟨rfl, rest⟩ := List.cons.inj (eq : a :: (as ++ t) = b :: (bs ++ zs))
    have h : (a != a || differs as bs) = true := h
    rw [bne_self_eq_false, Bool.false_or] at h
    exact differs_apart zs h ⟨t, rest⟩

theorem plain_end (x : String) {w : String} {c : Char} {cs : List Char}
    (ends : w.toList.reverse.dropWhile Char.isDigit = c :: cs) (result : differs resultEnd (c :: cs) = true)
    (application : differs applicationEnd (c :: cs) = true) : ¬ RowFactId (x ++ w) := by
  unfold RowFactId
  rw [nameEnd_append x ends]
  exact fun h => h.elim (differs_apart _ result) (differs_apart _ application)

theorem plain_count {x : String} (h : ¬ RowFactId x) (k : Nat) : ¬ RowFactId (x ++ toString k) := by
  unfold RowFactId at h ⊢
  rwa [nameEnd_count]

theorem result_id (x : String) (k : Nat) : RowFactId (x ++ ":result" ++ toString k) := by
  unfold RowFactId
  rw [nameEnd_count, nameEnd_append x (w := ":result") (c := 't') (cs := ['l', 'u', 's', 'e', 'r', ':']) (by decide)]
  exact .inl (List.prefix_append _ _)

theorem application_id (x : String) (k : Nat) : RowFactId (x ++ ":application" ++ toString k) := by
  unfold RowFactId
  rw [nameEnd_count, nameEnd_append x (w := ":application") (c := 'n')
    (cs := ['o', 'i', 't', 'a', 'c', 'i', 'l', 'p', 'p', 'a', ':']) (by decide)]
  exact .inr (List.prefix_append _ _)

theorem plain_row (x : String) (k : Nat) : ¬ RowFactId (x ++ ":row" ++ toString k) :=
  plain_count (plain_end x (c := 'w') (cs := ['o', 'r', ':']) (by decide) (by decide) (by decide)) k

theorem plain_type (x : String) (k : Nat) : ¬ RowFactId (x ++ ":type" ++ toString k) :=
  plain_count (plain_end x (c := 'e') (cs := ['p', 'y', 't', ':']) (by decide) (by decide) (by decide)) k

theorem plain_measure (x : String) (k : Nat) : ¬ RowFactId (x ++ ":measure" ++ toString k) :=
  plain_count (plain_end x (c := 'e') (cs := ['r', 'u', 's', 'a', 'e', 'm', ':']) (by decide) (by decide)
    (by decide)) k

theorem plain_least (x : String) : ¬ RowFactId (x ++ ":const0") :=
  plain_end x (c := 't') (cs := ['s', 'n', 'o', 'c', ':']) (by decide) (by decide) (by decide)

theorem plain_most (x : String) : ¬ RowFactId (x ++ ":const1") :=
  plain_end x (c := 't') (cs := ['s', 'n', 'o', 'c', ':']) (by decide) (by decide) (by decide)

theorem plain_formation (x : String) : ¬ RowFactId (x ++ ":formation") :=
  plain_end x (c := 'n') (cs := ['o', 'i', 't', 'a', 'm', 'r', 'o', 'f', ':']) (by decide) (by decide) (by decide)

theorem plain_invariant (x : String) (k : Nat) : ¬ RowFactId (x ++ " invariant " ++ toString k) :=
  plain_count (plain_end x (c := ' ') (cs := ['t', 'n', 'a', 'i', 'r', 'a', 'v', 'n', 'i', ' ']) (by decide)
    (by decide) (by decide)) k

theorem plain_case (x : String) (k : Nat) : ¬ RowFactId (x ++ ":" ++ toString k) :=
  plain_count (plain_end x (c := ':') (cs := []) (by decide) (by decide) (by decide)) k

theorem RowFactId.tabled {x : String} (h : RowFactId x) : Tabled x := by
  have first : ∀ {c : Char} {cs : List Char}, c :: cs <+: nameEnd x → stem x = some c := by
    intro c cs start
    obtain ⟨rest, eq⟩ := start
    show (nameEnd x).head? = some c
    rw [← eq]
    rfl
  exact h.imp first first

/-! ## Ordinary steps -/

variable {σ : StateSetting}

/-- `t` has the facts of `s`, and none it has beside them is named as a fact of
an operation. -/
structure Ordinary (s t : State σ) : Prop where
  keeps : ∀ f ∈ s.facts, f ∈ t.facts
  plain : ∀ f ∈ t.facts, f ∈ s.facts ∨ ¬ RowFactId f.id

namespace Ordinary

theorem refl (s : State σ) : Ordinary s s := ⟨fun _ h => h, fun _ h => .inl h⟩

theorem same {s t : State σ} (h : t.facts = s.facts) : Ordinary s t :=
  ⟨fun _ mem => by rw [h]; exact mem, fun _ mem => .inl (by rw [← h]; exact mem)⟩

theorem trans {s t u : State σ} (h : Ordinary s t) (h' : Ordinary t u) : Ordinary s u :=
  ⟨fun f mem => h'.keeps f (h.keeps f mem), fun f mem => (h'.plain f mem).elim (h.plain f) .inr⟩

theorem addFact (s : State σ) {id : String} (no : ¬ RowFactId id) (c : Cond) (f : Stated) (src : FactSource)
    (route : Option (String × String)) : Ordinary s (s.addFact id c f src route) := by
  refine ⟨fun g mem => (mem_addFact s id c f src route g).2 (.inl mem), fun g mem => ?_⟩
  rcases (mem_addFact s id c f src route g).1 mem with old | ⟨eq, _⟩
  · exact .inl old
  · rw [eq]
    exact .inr no

theorem addRead (s : State σ) {id : String} (no : ¬ RowFactId id) (c : Cond) (f : Stated) (src : FactSource)
    (route : Option (String × String)) : Ordinary s (s.addRead id c f src route) := by
  unfold State.addRead
  split
  · exact addFact s no c f src route
  · exact refl s

theorem foldl {α : Type} (g : State σ → α → State σ) (each : ∀ s x, Ordinary s (g s x)) :
    ∀ (l : List α) (s : State σ), Ordinary s (l.foldl g s)
  | [], s => refl s
  | x :: l, s => (each s x).trans (foldl g each l (g s x))

theorem addNode (s : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) : Ordinary s (s.addNode name k ty) :=
  same (addNode_facts _ _ _ _)

theorem alias (s : State σ) (name x : String) : Ordinary s (s.alias name x) := same (alias_facts _ _ _)

theorem addTypeFacts (s : State σ) (site value : String) (ty : σ.Ty) : Ordinary s (s.addTypeFacts site value ty) := by
  unfold State.addTypeFacts
  refine foldl _ (fun s x => ?_) _ s
  obtain ⟨f, i⟩ := x
  exact addFact s (plain_type _ _) _ _ _ _

theorem addValue (s : State σ) (name : String) (v : SVal) (ty : σ.Ty) : Ordinary s (s.addValue name v ty) := by
  unfold State.addValue
  split
  · exact refl s
  · exact (addNode _ _ _ _).trans (addTypeFacts _ _ _ _)

theorem addSame (s : State σ) (name : String) (v : SVal) (ty : σ.Ty) : Ordinary s (s.addSame name v ty) := by
  unfold State.addSame
  split
  · exact (alias _ _ _).trans (addTypeFacts _ _ _ _)
  · exact addValue _ _ _ _

theorem readVer (s : State σ) (name ver : String) (path : SPath) : Ordinary s (s.readVer name ver path) := by
  unfold State.readVer
  dsimp only
  repeat' split
  all_goals first
    | exact refl s
    | exact (alias _ _ _).trans (addTypeFacts _ _ _ _)
    | exact addValue _ _ _ _

theorem readInto (s : State σ) (name root : String) (path : SPath) : Ordinary s (s.readInto name root path) := by
  unfold State.readInto
  repeat' split
  all_goals first
    | exact refl s
    | exact readVer _ _ _ _
    | exact addValue _ _ _ _

theorem applyRow (s : State σ) (name r : String) (args : List String) (ty : σ.Ty) :
    Ordinary s (s.applyRow name r args ty) := by
  unfold State.applyRow
  dsimp only
  split
  · exact alias _ _ _
  · refine (addValue _ _ _ _).trans (foldl _ (fun s x => ?_) _ _)
    obtain ⟨f, i⟩ := x
    exact addFact s (plain_row _ _) _ _ _ _

theorem measureRead (s : State σ) (name x m : String) (linked : Bool) :
    Ordinary s (s.measureRead name x m linked) := by
  unfold State.measureRead
  dsimp only
  split
  · refine (addValue _ _ _ _).trans (foldl _ (fun s x => ?_) _ _)
    obtain ⟨f, i⟩ := x
    exact addFact s (plain_measure _ _) _ _ _ _
  · exact refl s

theorem measureOf (s : State σ) (name x m : String) : Ordinary s (s.measureOf name x m) := by
  unfold State.measureOf
  dsimp only
  split
  · refine (addSame _ _ _ _).trans (foldl _ (fun s x => ?_) _ _)
    obtain ⟨f, i⟩ := x
    exact addFact s (plain_measure _ _) _ _ _ _
  · exact refl s

theorem constRead (s : State σ) (name c : String) : Ordinary s (s.constRead name c) := by
  have root : Ordinary s (s.constRoot c) := by
    unfold State.constRoot
    dsimp only
    split
    · exact same (addNode_facts _ _ _ _)
    · exact refl s
  have read := root.trans (readInto (s.constRoot c) name (State.constRootName c) [])
  unfold State.constRead
  dsimp only
  split
  · exact (read.trans (addFact _ (plain_least _) _ _ _ _)).trans (addFact _ (plain_most _) _ _ _ _)
  · exact read

theorem readPlace (s : State σ) (name root : String) (path : SPath) : Ordinary s (s.readPlace name root path) := by
  unfold State.readPlace
  repeat' split
  all_goals first
    | exact refl s
    | exact readInto _ _ _ _
    | exact addValue _ _ _ _

theorem readMeasured (s : State σ) (name root : String) (path : SPath) (m : String) :
    Ordinary s (s.readMeasured name root path m) := by
  unfold State.readMeasured
  dsimp only
  repeat' split
  all_goals first
    | exact refl s
    | exact readPlace _ _ _ _
    | exact alias _ _ _
    | exact addNode _ _ _ _

theorem readThrough (s : State σ) (name ref : String) (path : SPath) : Ordinary s (s.readThrough name ref path) := by
  unfold State.readThrough
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first
    | exact refl s
    | exact readVer _ _ _ _
    | exact (alias _ _ _).trans (addTypeFacts _ _ _ _)
    | exact addValue _ _ _ _

theorem readMeasuredThrough (s : State σ) (name ref : String) (path : SPath) (m : String) :
    Ordinary s (s.readMeasuredThrough name ref path m) := by
  unfold State.readMeasuredThrough
  repeat' split
  all_goals first
    | exact refl s
    | exact readThrough _ _ _ _
    | exact alias _ _ _
    | exact addNode _ _ _ _

theorem formRef (s : State σ) (name root : String) (path : SPath) (ty : σ.Ty) (e : Option Term) :
    Ordinary s (s.formRef name root path ty e) := by
  unfold State.formRef
  dsimp only
  split
  · split
    · exact (((addValue _ _ _ _).trans (readPlace _ _ _ _)).trans (measureRead _ _ _ _ _)).trans
        (addFact _ (plain_formation _) _ _ _ _)
    · exact addValue _ _ _ _
  · exact refl s

theorem formRange (s : State σ) (name length root : String) (path : SPath) (ty : σ.Ty) (selector : Capture)
    (e : Term) : Ordinary s (s.formRange name length root path ty selector e) := by
  unfold State.formRange
  dsimp only
  split
  · exact refl s
  · exact ((addValue _ _ _ _).trans (addValue _ _ _ _)).trans (addFact _ (plain_formation _) _ _ _ _)

theorem slice (s : State σ) (name length ref : String) (mode : RangeMode) (lo hi : String) (ty : σ.Ty) (e : Term) :
    Ordinary s (s.slice name length ref mode lo hi ty e) :=
  ((addValue _ _ _ _).trans (addValue _ _ _ _)).trans (addFact _ (plain_formation _) _ _ _ _)

theorem selectEntries (s : State σ) (name length map set : String) (ty : σ.Ty) (e : Term) :
    Ordinary s (s.selectEntries name length map set ty e) :=
  ((addValue _ _ _ _).trans (addValue _ _ _ _)).trans (addFact _ (plain_formation _) _ _ _ _)

theorem declare (s : State σ) (x root v ver : String) : Ordinary s (s.declare x root v ver) := by
  unfold State.declare
  dsimp only
  split
  · exact same (addNode_facts _ _ _ _)
  · exact refl s

theorem write (s : State σ) (root : String) (place : SPath) (w : WriteKind) (ver : String) :
    Ordinary s (s.write root place w ver) := by
  unfold State.write
  dsimp only
  repeat' split
  all_goals first
    | exact refl s
    | exact same (addNode_facts _ _ _ _)

theorem writeThrough (s : State σ) (ref : String) (targets : List RefTarget) (place : SPath) (w : WriteKind)
    (ver : String) (region : State.ThroughSource) : Ordinary s (s.writeThrough ref targets place w ver region) := by
  unfold State.writeThrough
  refine foldl _ (fun s x => ?_) _ s
  obtain ⟨t, i⟩ := x
  dsimp only
  repeat' split
  all_goals first
    | exact refl s
    | exact same ((addNode_facts _ _ _ _).trans (addNode_facts _ _ _ _))

theorem arm (s : State σ) (x : String) (arms : List ArmPattern) (k : Nat) {site : String} (no : ¬ RowFactId site) :
    Ordinary s (s.arm x arms k site) := by
  unfold State.arm
  dsimp only
  generalize arms[k]? = found
  rcases found with _ | (v | e | _)
  · exact refl s
  · exact addFact _ no _ _ _ _
  · exact addFact _ no _ _ _ _
  · refine foldl _ (fun s a => ?_) _ s
    obtain ⟨p, i⟩ := a
    cases p with
    | variant v => exact addFact _ (plain_case _ _) _ _ _ _
    | literal e => exact addFact _ (plain_case _ _) _ _ _ _
    | other => exact refl s

theorem atomicEntry (s : State σ) (root ver : String) (ty : σ.Ty) (site : String) :
    Ordinary s (s.atomicEntry root ver ty site) := by
  have opened : Ordinary s { (s.addNode ver (.ver .base) ty).setRoot root ver with
      known := ((s.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) } :=
    same (addNode_facts _ _ _ _)
  unfold State.atomicEntry
  dsimp only
  refine (opened.trans (readInto _ _ _ _)).trans (foldl _ (fun t a => ?_) _ _)
  obtain ⟨c, i⟩ := a
  dsimp only
  split
  · exact addRead _ (plain_invariant _ _) _ _ _ _
  · exact refl t

private theorem nameStep (ev : String → Option String) {a : State σ × ReadMap} (none_ : Unasked a.2) (x : String) :
    Ordinary a.1 (Extend.nameStep ev a x).1 ∧ Unasked (Extend.nameStep ev a x).2 := by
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

theorem binderEdge (s : State σ) (x upper : String) (inside : Bool) {site : String} (no : ¬ RowFactId site) :
    Ordinary s (s.binderEdge x upper inside site) := by
  have read : Ordinary s (s.valuesFor [x, upper] (fun _ => none) (some [])).1 := by
    rw [Extend.valuesFor_eq]
    have go : ∀ (l : List String) (a : State σ × ReadMap), Unasked a.2 →
        Ordinary a.1 (l.foldl (Extend.nameStep fun _ => none) a).1 := by
      intro l
      induction l with
      | nil => exact fun a _ => refl a.1
      | cons x l ih => exact fun a none_ => (nameStep _ none_ x).1.trans (ih _ (nameStep _ none_ x).2)
    refine go _ (s, _) ?_
    exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  unfold State.binderEdge
  generalize s.valuesFor [x, upper] (fun _ => none) (some []) = a at read ⊢
  obtain ⟨t, m⟩ := a
  dsimp only at read ⊢
  repeat' split
  all_goals first
    | exact read.trans (addFact _ no _ _ _ _)
    | exact read

end Ordinary

/-- An act whose own fact has no name of an operation's fact. -/
def OrdinarySite : Act σ → Prop
  | .arm _ _ _ site | .branch _ _ site | .binder _ _ _ site => ¬ RowFactId site
  | _ => True

/-- **An ordinary step keeps each fact and adds none named as an operation's.** -/
theorem perform_ordinary (s : State σ) {act : Act σ} (site : OrdinarySite act) : Ordinary s (s.perform act) := by
  cases act with
  | lit | construct | own => exact .addValue _ _ _ _
  | read => exact .readPlace _ _ _ _
  | readThrough => exact .readThrough _ _ _ _
  | row => exact .applyRow _ _ _ _ _
  | measureThrough => exact (Ordinary.readMeasuredThrough _ _ _ _ _).trans (.measureOf _ _ _ _)
  | measureAt => exact (Ordinary.readMeasured _ _ _ _ _).trans (.measureOf _ _ _ _)
  | lengthOf => exact .addSame _ _ _ _
  | constant => exact .constRead _ _ _
  | form => exact .formRef _ _ _ _ _ _
  | formRange => exact .formRange _ _ _ _ _ _ _ _
  | refPart => exact .addValue _ _ _ _
  | slice => exact .slice _ _ _ _ _ _ _ _ _
  | entries => exact .selectEntries _ _ _ _ _ _ _
  | declare => exact .declare _ _ _ _ _
  | write => exact .write _ _ _ _ _
  | through =>
    dsimp only [State.perform]
    exact .writeThrough _ _ _ _ _ _ _
  | branch => exact .addFact _ site _ _ _ _
  | arm => exact .arm _ _ _ _ site
  | atomic => exact .atomicEntry _ _ _ _ _
  | binder => exact .binderEdge _ _ _ _ site
  | leave => exact .same rfl

end StateProof
end Kernel
