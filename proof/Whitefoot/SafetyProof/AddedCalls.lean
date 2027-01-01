module

import all Init.Data.ToString.Extra
public import Whitefoot.SafetyProof.OrdinaryFacts
public import Whitefoot.StateProof.Selections
public import Whitefoot.StateProof.Extend.Call

/-!
# A call from two states that differ in an operation's facts [CALL-6, STATE-3]

`AddedFacts` shows that a step takes two states that differ in their facts alone
to two such states. Here the same is shown of a call. Its formation reads no fact
(`FactsDiffer.callFormed`), and what its continuation makes of the one it makes
of the other (`Differ.callContinuation`): the versions of what it writes, its
result, the reads its postconditions ask for and the facts they give.

A call names some of what it makes by its site, a program point, so it is not
enough here that the two states name the same facts by words. The facts that only
one of them has must be those of an operation (`RowFactId`), whose names no call
gives.
-/

@[expose] public section


namespace Kernel
namespace StateProof

/-! ## Names a call chooses -/

/-- No name made of `x` by primes is one `N` holds of. -/
def Unprimed (N : String → Prop) (x : String) : Prop := ∀ k, ¬ N (primed k x)

theorem plain_prime (x : String) : ¬ RowFactId (x ++ "'") :=
  plain_end x (c := '\'') (cs := []) (by decide) (by decide) (by decide)

theorem unprimed_row {x : String} (h : ¬ RowFactId x) : Unprimed RowFactId x := by
  intro k
  induction k generalizing x with
  | zero => exact h
  | succ k ih => exact ih (plain_prime x)

theorem unprimed_stored (site : String) (k : Nat) : Unprimed RowFactId s!"{site} row {k}" :=
  unprimed_row (plain_count (plain_end site (w := " row ") (c := ' ') (cs := ['w', 'o', 'r', ' ']) (by decide)
    (by decide) (by decide)) k)

theorem unprimed_entry (site p : String) : Unprimed RowFactId s!"{site} {p}^ at entry" :=
  unprimed_row (plain_end (site ++ " " ++ p) (w := "^ at entry") (c := 'y')
    (cs := ['r', 't', 'n', 'e', ' ', 't', 'a', ' ', '^']) (by decide) (by decide) (by decide))

theorem unprimed_exit (site p : String) : Unprimed RowFactId s!"{site} {p}^ at the exit" :=
  unprimed_row (plain_end (site ++ " " ++ p) (w := "^ at the exit") (c := 't')
    (cs := ['i', 'x', 'e', ' ', 'e', 'h', 't', ' ', 't', 'a', ' ', '^']) (by decide) (by decide) (by decide))

/-- The name chosen depends only on which names made of it by primes are taken. -/
theorem freshName_primes {U V : List String} {x : String} (same : ∀ k, primed k x ∈ U ↔ primed k x ∈ V) :
    freshName U x = freshName V x := by
  obtain ⟨k, first, before⟩ := freshName_primed U x
  obtain ⟨l, second, earlier⟩ := freshName_primed V x
  have outU := RelSubst.freshName_not_mem U x
  have outV := RelSubst.freshName_not_mem V x
  rw [first] at outU ⊢
  rw [second] at outV ⊢
  rcases Nat.lt_trichotomy k l with less | rfl | less
  · exact absurd ((same k).2 (earlier k less)) outU
  · rfl
  · exact absurd ((same l).1 (before l less)) outV

theorem worded_observation (x : String) : Worded ("observation " ++ x) :=
  Worded.append ⟨'o', ['b', 's', 'e', 'r', 'v', 'a', 't', 'i', 'o', 'n', ' '], by decide, by decide⟩ x

theorem worded_projection (x : String) : Worded ("projection " ++ x) :=
  Worded.append ⟨'p', ['r', 'o', 'j', 'e', 'c', 't', 'i', 'o', 'n', ' '], by decide, by decide⟩ x

theorem worded_slot (x : String) : Worded ("slot " ++ x) :=
  Worded.append ⟨'s', ['l', 'o', 't', ' '], by decide, by decide⟩ x

theorem worded_selection (x : String) : Worded ("selection " ++ x) :=
  Worded.append ⟨'s', ['e', 'l', 'e', 'c', 't', 'i', 'o', 'n', ' '], by decide, by decide⟩ x

theorem worded_guarded (x : String) : Worded ("guarded " ++ x) :=
  Worded.append ⟨'g', ['u', 'a', 'r', 'd', 'e', 'd', ' '], by decide, by decide⟩ x

variable {σ : StateSetting}

/-! ## What both states answer alike -/

namespace FactsDiffer

variable {s t : State σ}

theorem placeTy (h : FactsDiffer s t) : t.placeTy = s.placeTy := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl

theorem depKept (h : FactsDiffer s t) : t.depKept = s.depKept := by obtain ⟨⟨F, rfl⟩, _⟩ := h; rfl

theorem knownSelection (h : FactsDiffer s t) : t.knownSelection = s.knownSelection := by
  funext m x ref target atEntry activation ver
  unfold State.knownSelection
  rw [h.formal?, h.versionRead, h.canon, h.depKept]

theorem singleTarget (h : FactsDiffer s t) : t.singleTarget = s.singleTarget := by
  funext x
  unfold State.singleTarget
  rw [h.targetsOf, h.nodes]

theorem hasAlternatives (h : FactsDiffer s t) : t.hasAlternatives = s.hasAlternatives := by
  funext x
  unfold State.hasAlternatives
  rw [h.targetsOf, h.nodes]

theorem partsKnown (h : FactsDiffer s t) : t.partsKnown = s.partsKnown := by
  funext m x atEntry u
  unfold State.partsKnown
  rw [h.formal?, h.depKept]

theorem alternativeReads (h : FactsDiffer s t) : t.alternativeReads = s.alternativeReads := by
  funext known ts version ty
  unfold State.alternativeReads
  rw [h.projectionOf, h.versionRead, h.placeTy]

theorem alternativeVal (h : FactsDiffer s t) : t.alternativeVal = s.alternativeVal := by
  funext known ts version ty
  unfold State.alternativeVal
  rw [h.alternativeReads]

theorem tableCall (h : FactsDiffer s t) (info : CallInfo σ) (op : String) :
    Kernel.tableCall t info op = Kernel.tableCall s info op := by
  unfold Kernel.tableCall
  simp only [h.canon, h.targetsOf, h.nodes, h.rootVer, h.writeSource, h.locationsOf]

theorem callResult (h : FactsDiffer s t) (info : CallInfo σ) :
    Kernel.callResult σ t info = Kernel.callResult σ s info := by
  unfold Kernel.callResult
  cases σ.rowOp info.callee with
  | none => rfl
  | some op =>
    dsimp only
    rw [h.tableCall]

/-- **A call is formed in the one exactly where it is in the other.** -/
theorem callFormed (h : FactsDiffer s t) (info : CallInfo σ) : info.formedIn t = info.formedIn s := by
  have targets := h.targetsOf
  have places := h.placesKnown
  obtain ⟨⟨F, rfl⟩, _⟩ := h
  unfold CallInfo.formedIn CallInfo.argumentsFormed
  simp only [targets, places] <;> rfl

end FactsDiffer

/-! ## The reads a call's postconditions ask for -/

/-- Two states of a map being built, with one map: the states are related. -/
def Maps (N : String → Prop) {α : Type} (a b : State σ × α) : Prop := Differ N a.1 b.1 ∧ b.2 = a.2

theorem Maps.foldl {N : String → Prop} {α β : Type} {f g : State σ × α → β → State σ × α}
    (step : ∀ (a b : State σ × α) (x : β), Maps N a b → Maps N (f a x) (g b x)) :
    ∀ (l : List β) {a b : State σ × α}, Maps N a b → Maps N (l.foldl f a) (l.foldl g b)
  | [], _, _, h => h
  | x :: l, _, _, h => foldl step l (step _ _ x h)

namespace Differ

variable {N : String → Prop} {s t : State σ}

theorem unused (h : Differ N s t) {base : String} (off : Unprimed N base) (extra : List String) :
    t.unused base extra = s.unused base extra := by
  unfold State.unused
  rw [h.facts.nodes, h.facts.aliases, h.facts.roots]
  refine freshName_primes fun k => ?_
  simp only [List.mem_append, h.ids (off k)]

theorem guardRead (h : Differ N s t) (ts : List RefTarget) (src : Option String) :
    Maps N (s.guardRead ts src) (t.guardRead ts src) := by
  unfold State.guardRead
  rw [h.facts.tyOf, h.facts.unused (worded_guarded (src.getD "")) []]
  split
  · exact ⟨h, rfl⟩
  · exact ⟨h, rfl⟩
  · exact ⟨h.addNode _ _ _, rfl⟩

theorem lengthNode (h : Differ N s t) (ref : String) : Maps N (s.lengthNode ref) (t.lengthNode ref) := by
  unfold State.lengthNode
  dsimp only
  rw [h.facts.canon, h.facts.nodes, h.facts.unused (worded_length ref) []]
  split
  · exact ⟨h, rfl⟩
  · exact ⟨h.addNode _ _ _, rfl⟩

theorem lengthRead (h : Differ N s t) (ref : String) :
    Maps N (StateProof.lengthRead s ref) (StateProof.lengthRead t ref) := by
  obtain ⟨next, same⟩ := h.lengthNode ref
  unfold StateProof.lengthRead
  rw [same]
  exact ⟨next.addTypeFacts _ _ _, rfl⟩

theorem mapLeg (h : Differ N s t) (m : ReadMap) (x ref : String) (target : RefTarget) (ty : σ.Ty)
    (atEntry activation : Bool) (ver : String) {name : String} (off : Unprimed N name) :
    Maps N (s.mapLeg m x ref target ty atEntry activation ver name)
      (t.mapLeg m x ref target ty atEntry activation ver name) := by
  unfold State.mapLeg
  simp only [h.facts.isVer, h.facts.knownSelection, h.facts.placeTy, h.facts.rangeSource, h.facts.projectionOf,
    h.facts.formal?, h.facts.versionRead, h.facts.readKey, h.facts.unused (worded_observation name) [],
    h.facts.unused (worded_projection name) [], h.facts.unused (worded_slot name) [],
    h.facts.unused (worded_selection name) [], h.unused off []]
  repeat' split
  all_goals first
    | exact ⟨h, rfl⟩
    | exact ⟨h.addNode _ _ _, rfl⟩
    | exact ⟨h.readVer _ _ _, by rw [(h.readVer _ _ _).facts.canon]⟩
    | (simp_all; done)

/-- The length of the run a selection is of, where one of its two reads is asked for. -/
private def captured (s : State σ) (target : RefTarget) (ref : String) (now old : Option String) :
    State σ × Option String :=
  if !target.capture.isRun || (now.isNone && old.isNone) then (s, none) else StateProof.lengthRead s ref

/-- What `State.mapSelections` does once it has the two reads. -/
private def guarded (s : State σ) (m : ReadMap) (x ref : String) (target : RefTarget) (now old : Option String) :
    State σ × ReadMap :=
  let len := captured s target ref now old
  let gs := if target.choice.isNone && target.cond.isEmpty then [] else [target]
  let c := len.1.guardRead gs now
  let i := c.1.guardRead gs old
  let n := i.1.guardRead gs len.2
  (n.1, { m with
    deref := fun y => if y == x then c.2 else m.deref y
    entryDeref := fun y => if y == x then i.2 else m.entryDeref y
    length := fun y => if y == x then n.2 else m.length y })

private theorem guarded_differ (h : Differ N s t) (m : ReadMap) (x ref : String) (target : RefTarget)
    (now old : Option String) : Maps N (guarded s m x ref target now old) (guarded t m x ref target now old) := by
  have len : Maps N (captured s target ref now old) (captured t target ref now old) := by
    unfold captured
    split
    · exact ⟨h, rfl⟩
    · exact h.lengthRead ref
  unfold guarded
  generalize captured s target ref now old = a at len ⊢
  generalize captured t target ref now old = b at len ⊢
  obtain ⟨s, n⟩ := a
  obtain ⟨t, k⟩ := b
  obtain ⟨h, same⟩ := len
  dsimp only at h same ⊢
  subst same
  generalize (if target.choice.isNone && target.cond.isEmpty then [] else [target]) = gs
  obtain ⟨h1, e1⟩ := h.guardRead gs now
  obtain ⟨h2, e2⟩ := h1.guardRead gs old
  obtain ⟨h3, e3⟩ := h2.guardRead gs k
  exact ⟨h3, by rw [e1, e2, e3]⟩

theorem mapSelections (h : Differ N s t) (m : ReadMap) (x ref : String) (target : RefTarget)
    (entry : Option (String × String)) {name : String} (activation : Bool) (off : Unprimed N name)
    (offs : ∀ e, entry = some e → Unprimed N e.2) :
    Maps N (s.mapSelections m x ref target entry name activation)
      (t.mapSelections m x ref target entry name activation) := by
  cases root : s.rootVer target.root with
  | none =>
    unfold State.mapSelections
    rw [h.facts.rootVer, root]
    exact ⟨h, rfl⟩
  | some ver =>
    cases type : (s.tyOf (s.canon ref)).bind σ.referent with
    | none =>
      unfold State.mapSelections
      rw [h.facts.rootVer, h.facts.tyOf, h.facts.canon, root, type]
      exact ⟨h, rfl⟩
    | some ty =>
      rw [StateProof.mapSelections_eq root type, StateProof.mapSelections_eq (t := t)
        (by rw [h.facts.rootVer]; exact root) (by rw [h.facts.tyOf, h.facts.canon]; exact type)]
      have one := h.mapLeg m x ref target ty false activation ver off
      generalize s.mapLeg m x ref target ty false activation ver name = a at one ⊢
      generalize t.mapLeg m x ref target ty false activation ver name = b at one ⊢
      obtain ⟨s1, m1, o1⟩ := a
      obtain ⟨t1, r⟩ := b
      obtain ⟨h1, same⟩ := one
      dsimp only at h1 same
      subst same
      cases entry with
      | none => exact guarded_differ h1 m1 x ref target o1 none
      | some e =>
        have two := h1.mapLeg m1 x ref target ty true activation e.1 (offs e rfl)
        dsimp only
        generalize s1.mapLeg m1 x ref target ty true activation e.1 e.2 = a at two ⊢
        generalize t1.mapLeg m1 x ref target ty true activation e.1 e.2 = b at two ⊢
        obtain ⟨s2, m2, o2⟩ := a
        obtain ⟨t2, r⟩ := b
        obtain ⟨h2, same⟩ := two
        dsimp only at h2 same
        subst same
        exact guarded_differ h2 m2 x ref target o1 o2

private theorem alternativeStep_differ (base : FactsDiffer s t) (ts : List RefTarget) (x ref : String) (ty : σ.Ty)
    (entryVers : String → Option String) {a b : State σ × ReadMap} (h : Maps N a b) (atEntry : Bool) :
    Maps N (alternativeStep s ts x ref ty entryVers a atEntry) (alternativeStep t ts x ref ty entryVers b atEntry) := by
  obtain ⟨a, m⟩ := a
  obtain ⟨b, n⟩ := b
  obtain ⟨h, same⟩ := h
  dsimp only at h same
  subst same
  unfold alternativeStep
  dsimp only
  rw [base.rootVer, base.isVer, base.partsKnown, base.alternativeReads, base.alternativeVal,
    h.facts.unused (worded_observation ref) []]
  generalize (if atEntry = true then entryVers else s.rootVer) = version
  split
  · exact ⟨h, rfl⟩
  · exact ⟨h.addNode _ _ _, rfl⟩

private theorem alternativeLength_differ (x ref : String) (ts : List RefTarget) (isRange : Bool)
    {a b : State σ × ReadMap} (h : Maps N a b) :
    Maps N (Extend.alternativeLength x ref ts isRange a) (Extend.alternativeLength x ref ts isRange b) := by
  obtain ⟨a, m⟩ := a
  obtain ⟨b, n⟩ := b
  obtain ⟨h, same⟩ := h
  dsimp only at h same
  subst same
  unfold Extend.alternativeLength
  dsimp only
  split
  · exact ⟨h, rfl⟩
  · obtain ⟨h1, e1⟩ := h.lengthNode ref
    rw [e1]
    obtain ⟨h2, e2⟩ := h1.guardRead ts (some (a.lengthNode ref).2)
    exact ⟨h2, by rw [e2]⟩

theorem mapAlternatives (h : Differ N s t) (m : ReadMap) (x ref : String) (entryVers : String → Option String) :
    Maps N (s.mapAlternatives m x ref entryVers) (t.mapAlternatives m x ref entryVers) := by
  rw [Extend.mapAlternatives_eq, Extend.mapAlternatives_eq, h.facts.hasAlternatives, h.facts.tyOf, h.facts.canon,
    h.facts.targetsOf, h.facts.nodes]
  split
  · exact ⟨h, rfl⟩
  · split
    · exact ⟨h, rfl⟩
    · exact alternativeLength_differ x ref _ _ (Maps.foldl
        (fun _ _ atEntry same => alternativeStep_differ h.facts _ x ref _ entryVers same atEntry) [false, true] ⟨h, rfl⟩)

theorem addMapped (h : Differ N s t) (id : String) (f : Stated) (m : ReadMap) (src : FactSource)
    (route : Option (String × String) := none) :
    Differ N (s.addMapped id f m src route) (t.addMapped id f m src route) := by
  unfold State.addMapped
  split
  · exact h.addRead _ _ _ _ _
  · exact h

/-! ## The continuation -/

theorem callWritten (h : Differ N s t) (info : CallInfo σ) :
    Differ N (Kernel.callWritten σ s info) (Kernel.callWritten σ t info) := by
  unfold Kernel.callWritten
  dsimp only
  rw [h.facts.canon, h.facts.roots, h.facts.locationsOf]
  refine Differ.foldl ?_ _ h
  intro a b x h
  obtain ⟨⟨r, row⟩, i⟩ := x
  dsimp only
  rw [h.facts.targetsOf, h.facts.nodes]
  exact h.writeThrough _ _ _ _ _ _

theorem storedStep (h : Differ RowFactId s t) (site : String) (c : TableCall) (x : Nat × TableTarget) :
    Differ RowFactId (Kernel.storedStep site c s x) (Kernel.storedStep site c t x) := by
  unfold Kernel.storedStep
  rw [h.facts.rootVer]
  split
  · rw [h.facts.tyOf]
    split
    · dsimp only
      rw [h.unused (unprimed_stored site x.1) []]
      exact (h.addNode _ _ _).setRoot _ _
    · exact h
  · exact h

theorem callValued (h : Differ RowFactId s t) (info : CallInfo σ) :
    Differ RowFactId (Kernel.callValued σ s info) (Kernel.callValued σ t info) := by
  unfold Kernel.callValued
  cases σ.rowOp info.callee with
  | none => exact h.callWritten info
  | some op =>
    dsimp only
    rw [h.facts.tableCall]
    exact Differ.foldl (fun _ _ x h => h.storedStep info.site _ x) _ (h.callWritten info)

theorem callReadMap (h : Differ RowFactId s t) (info : CallInfo σ) :
    Maps RowFactId (Kernel.callReadMap σ s info) (Kernel.callReadMap σ t info) := by
  have named := (h.callValued info).addValue info.result (Kernel.callResult σ s info) info.resultTy
  unfold Kernel.callReadMap
  dsimp only
  rw [h.facts.callResult, named.facts.canon]
  refine Maps.foldl ?_ info.refs ⟨named, rfl⟩
  intro a b x same
  obtain ⟨a, m⟩ := a
  obtain ⟨b, n⟩ := b
  obtain ⟨p, r⟩ := x
  obtain ⟨next, same⟩ := same
  dsimp only at next same ⊢
  subst same
  rw [h.facts.canon, h.facts.singleTarget, h.facts.rootVer]
  split
  · exact ⟨next, rfl⟩
  · split
    · refine next.mapSelections _ _ _ _ _ _ (unprimed_exit info.site p) fun e eq => ?_
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
      exact unprimed_entry info.site p
    · exact next.mapAlternatives _ _ _ _

/-! ## Private observations for contract measures

The map must agree both on whether an observation can be made and on
the name of each private node. The entry versions are supplied separately
because the call may have written a measured root. -/

private theorem privateMaps (h : Differ N s t) {hint : String} (word : Worded hint)
    (kind : NodeKind) (ty : σ.Ty) :
    Maps N (s.privateNode hint kind ty) (t.privateNode hint kind ty) := by
  unfold State.privateNode
  rw [h.facts.nodes, h.facts.unused word []]
  split
  · exact ⟨h, rfl⟩
  · exact ⟨h.addNode _ _ _, rfl⟩

private def OptionalMaps (N : String → Prop) {α : Type} (a b : Option (State σ × α)) : Prop :=
  match a, b with
  | none, none => True
  | some x, some y => Maps N x y
  | _, _ => False

private theorem sameBind {α β : Type} {x : Option α} {f g : α → Option (State σ × β)}
    (step : ∀ a, OptionalMaps N (f a) (g a)) :
    OptionalMaps N (x >>= f) (x >>= g) := by
  cases x with
  | none => exact True.intro
  | some a => exact step a

private theorem measureMaps (h : Differ N s t) (entry : String → Option String)
    (ref actual : String) (suffix : SPath) (label : String) :
    OptionalMaps N (s.checkedBase entry ref actual suffix label)
      (t.checkedBase entry ref actual suffix label) := by
  have version : @State.refReadVersion σ t = @State.refReadVersion σ s := by
    funext ver ty r path origin target m
    unfold State.refReadVersion
    rw [h.facts.isVer, h.facts.isVal, h.facts.versionRead, h.facts.measureKnown, h.facts.tyOf,
      h.facts.plainSource, h.facts.offsetHeld, h.facts.rangeSource]
  have layout : t.measureLayout = s.measureLayout := by
    funext r
    unfold State.measureLayout
    rw [h.facts.projectionOf, h.facts.tyOf]
  have source : t.measureSource = s.measureSource := by
    funext versions r path m
    unfold State.measureSource
    rw [h.facts.canon, h.facts.tyOf, h.facts.readTargets, version, layout]
  unfold State.checkedBase
  simp only [source, h.facts.canon, h.facts.tyOf]
  apply sameBind
  rintro ⟨ty, sv⟩
  apply sameBind
  intro base
  apply sameBind
  intro part
  apply sameBind
  intro _
  let path := suffix.canonical s.canon
  let sel (st : State σ) := st.privateOperand ("selected for " ++ actual) sv ty
  have selected : Maps N (sel s) (sel t) :=
    h.privateMaps (Worded.append (x := "selected for ") ⟨'s', "elected for ".toList, by decide, by decide⟩ actual) _ _
  let obs (st : State σ) := if path.isEmpty then ((sel st).1, actual) else
    let snap := (sel st).1.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
    snap.1.privateOperand ("part of " ++ actual) (.read snap.2 path) ty
  have observed : Maps N (obs s) (obs t) := by
    unfold obs
    split
    · exact ⟨selected.1, rfl⟩
    · have snap := selected.1.privateMaps (hint := "snapshot of " ++ actual)
        (Worded.append (x := "snapshot of ") ⟨'s', "napshot of ".toList, by decide, by decide⟩ actual) (.ver (.value actual)) base
      dsimp only
      rw [snap.2]
      exact snap.1.privateMaps (Worded.append (x := "part of ") ⟨'p', "art of ".toList, by decide, by decide⟩ actual) _ _
  let hint := "checked " ++ label ++ " of " ++ actual
  have word : Worded hint :=
    (((Worded.append (x := "checked ") ⟨'c', "hecked ".toList, by decide, by decide⟩ label).append " of ").append actual)
  change Maps N ((obs s).1.privateOperand hint (.checkedMeasure (obs s).2 (sel s).2 label) ty)
    ((obs t).1.privateOperand hint (.checkedMeasure (obs t).2 (sel t).2 label) ty)
  rw [observed.2, selected.2]
  exact observed.1.privateMaps word _ _

open ContractMeasures in
private theorem prepareMaps (h : Differ N s t) (m : ReadMap) (entry : String → Option String)
    (u : ReadUse) : OptionalMaps N (prepareOne s m entry u) (prepareOne t m entry u) := by
  have keys : inputKey t = inputKey s := by
    funext actual
    unfold inputKey
    rw [h.facts.node?]
  unfold prepareOne
  simp only [keys, h.facts.rootVer, h.facts.isVal, h.facts.tyOf, h.facts.canon]
  apply sameBind
  intro moment
  apply sameBind
  intro _
  apply sameBind
  intro ref
  apply sameBind
  intro actual
  apply sameBind
  intro input
  apply sameBind
  intro _
  split
  · rename_i base label _
    apply sameBind
    intro _
    apply sameBind
    intro path
    apply sameBind
    intro _
    apply sameBind
    intro _
    apply sameBind
    intro ty
    apply sameBind
    intro _
    have same := h.measureMaps (if moment then entry else s.rootVer) ref actual path label
    generalize s.checkedBase (if moment then entry else s.rootVer) ref actual path label = a at same ⊢
    generalize t.checkedBase (if moment then entry else s.rootVer) ref actual path label = b at same ⊢
    cases a <;> cases b
    case none.none => exact True.intro
    case none.some => exact False.elim same
    case some.none => exact False.elim same
    case some.some left right =>
      change Maps N left right at same
      exact ⟨same.1, congrArg (fun x => (⟨base, label, x⟩ : Binding)) same.2⟩
  · exact True.intro

open ContractMeasures in
private theorem prepare (h : Differ N s t) (m : ReadMap) (entry : String → Option String)
    (uses : List ReadUse) :
    Maps N (ContractMeasures.prepare s m entry uses) (ContractMeasures.prepare t m entry uses) := by
  unfold ContractMeasures.prepare
  refine Maps.foldl ?_ uses ⟨h, rfl⟩
  rintro ⟨a, l⟩ ⟨b, r⟩ u ⟨next, same⟩
  dsimp only at next same
  subst r
  have checked := next.prepareMaps m entry u
  unfold ContractMeasures.step
  dsimp only
  generalize prepareOne a m entry u = x at checked ⊢
  generalize prepareOne b m entry u = y at checked ⊢
  cases x <;> cases y
  case none.none => exact ⟨next, rfl⟩
  case none.some => exact False.elim checked
  case some.none => exact False.elim checked
  case some.some left right =>
    change Maps N left right at checked
    exact ⟨checked.1, congrArg (· :: l) checked.2⟩

private theorem post (h : Differ N s t) (bs : List ContractMeasures.Binding) (id : String)
    (body : Stated) (m : ReadMap) (route : Option (String × String) := none) :
    Differ N (ContractMeasures.addPost s bs id body m route)
      (ContractMeasures.addPost t bs id body m route) := by
  unfold ContractMeasures.addPost
  split
  · exact h.addRead _ _ _ _ _
  · exact h

/-- **A call's continuation takes states that differ in the facts of operations
to such states.** -/
theorem callContinuation (h : Differ RowFactId s t) (info : CallInfo σ) :
    Differ RowFactId (Kernel.callContinuation σ s info) (Kernel.callContinuation σ t info) := by
  have maps := h.callReadMap info
  unfold Kernel.callContinuation
  generalize Kernel.callReadMap σ s info = a at maps ⊢
  generalize Kernel.callReadMap σ t info = b at maps ⊢
  obtain ⟨a, m⟩ := a
  obtain ⟨b, n⟩ := b
  obtain ⟨next, same⟩ := maps
  dsimp only at next same ⊢
  subst same
  rw [h.facts.rootVer]
  have prepared := next.prepare n s.rootVer (info.returnClauses.flatMap fun p => p.1.readUses)
  rw [prepared.2]
  unfold ContractMeasures.posts
  refine Differ.foldl ?_ _ (Differ.foldl ?_ _ prepared.1)
  · intro a b x h
    obtain ⟨c, k⟩ := x
    exact h.post _ _ _ _ _
  · intro a b x h
    obtain ⟨e, k⟩ := x
    dsimp only
    generalize e.atResult info.contract.result = q
    obtain ⟨body, tag⟩ := q
    exact h.post _ _ _ _ _

end Differ

#print axioms FactsDiffer.callFormed
#print axioms Differ.callContinuation

end StateProof
end Kernel
