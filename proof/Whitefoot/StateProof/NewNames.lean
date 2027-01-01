module

public import Whitefoot.StateProof.CheckedPreparation
public import Whitefoot.StateProof.PointedNames
public import Whitefoot.StateProof.Growing
public import Whitefoot.StateProof.Selections
public import Whitefoot.StateProof.JoinStages
public import Whitefoot.StateProof.Extend.ValuesFor
public import Whitefoot.StateProof.Header.SavedNames

/-!
# The names a transfer gives what it makes

A transfer names a node it adds by a name of its act, of its join, header or
call, or by a word of its own. Where the names the code gives are unlike the
variable a quotient's certificate binds (`Unlike`), so is the name of every
node a transfer adds (`NamesFrom`): the words it chooses each have a letter
that variable's name lacks.
-/

@[expose] public section


namespace Kernel.StateProof

variable {σ : StateSetting}

/-- Each node of `t` that `s` lacks has a name unlike a quotient's bound variable. -/
def NamesFrom (s t : State σ) : Prop := ∀ n ∈ t.nodes, n ∈ s.nodes ∨ Unlike n.name

/-- A header's name and those of its counted binder are unlike a quotient's
bound variable. -/
def HeaderNamed (name : String) (counted : Option Counted) : Prop :=
  Unlike name ∧ ∀ b, counted = some b → Unlike b.value ∧ Unlike b.ver

namespace NamesFrom

variable {s t u : State σ}

theorem refl (s : State σ) : NamesFrom s s := fun _ mem => .inl mem

theorem trans (h : NamesFrom s t) (k : NamesFrom t u) : NamesFrom s u :=
  fun n mem => (k n mem).elim (h n) .inr

theorem same (eq : t.nodes = s.nodes) : NamesFrom s t := by
  intro n mem
  rw [eq] at mem
  exact .inl mem

theorem over (h : NamesFrom s t) (eq : u.nodes = t.nodes) : NamesFrom s u := h.trans (same eq)

theorem fold {α : Type} {step : State σ → α → State σ} (xs : List α)
    (each : ∀ s, ∀ x ∈ xs, NamesFrom s (step s x)) (s : State σ) : NamesFrom s (xs.foldl step s) := by
  induction xs generalizing s with
  | nil => exact refl _
  | cons x xs ih =>
    exact (each s x List.mem_cons_self).trans (ih (fun s y mem => each s y (List.mem_cons_of_mem _ mem)) _)

theorem folded {α β : Type} (state : α → State σ) (step : α → β → α)
    (each : ∀ a b, NamesFrom (state a) (state (step a b))) (xs : List β) (a : α) :
    NamesFrom (state a) (state (xs.foldl step a)) := by
  induction xs generalizing a with
  | nil => exact refl _
  | cons x xs ih => exact (each a x).trans (ih _)

/-! ## Names -/

theorem unused (s : State σ) {x : String} (h : Unlike x) (extra : List String) : Unlike (s.unused x extra) := by
  obtain ⟨c, here, no⟩ := h
  obtain ⟨tail, eq⟩ := unused_begins s x extra
  exact ⟨c, by rw [eq]; exact List.mem_append_left _ here, no⟩

theorem versionRead (ver : String) (p : SPath) : Unlike (versionReadName ver p) :=
  (Unlike.append (x := "v ") ⟨'v', by decide, by decide⟩ (readComponent ver)).append (SPath.key p)

theorem readKey (s : State σ) (ver : String) (p : SPath) : Unlike (s.readKey ver p) := by
  unfold State.readKey
  dsimp only
  split
  · exact unused _ (Unlike.append (x := "read ") ⟨'r', by decide, by decide⟩ _) _
  · exact versionRead _ _

theorem entryVersion (x : String) : Unlike (entryVerName x) :=
  Unlike.append (x := "entry ") ⟨'r', by decide, by decide⟩ x

/-! ## Reads -/

theorem node (s : State σ) {x : String} (h : Unlike x) (k : NodeKind) (ty : σ.Ty) :
    NamesFrom s (s.addNode x k ty) := by
  intro n mem
  unfold State.addNode at mem
  split at mem
  · exact .inl mem
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact .inr h
    · exact .inl mem

theorem rooted (s : State σ) {x : String} (h : Unlike x) (k : NodeKind) (ty : σ.Ty) (r ver : String) :
    NamesFrom s ((s.addNode x k ty).setRoot r ver) := node s h k ty

theorem value (s : State σ) {x : String} (h : Unlike x) (sv : SVal) (ty : σ.Ty) :
    NamesFrom s (s.addValue x sv ty) := by
  intro n mem
  rw [addValue_nodes] at mem
  exact node s h _ ty n mem

theorem alias (s : State σ) (site x : String) (ty : σ.Ty) :
    NamesFrom s ((s.alias site x).addTypeFacts site x ty) := same (Growing.aliased_nodes _ _ _ _)

theorem readVer (s : State σ) {x : String} (h : Unlike x) (ver : String) (path : SPath) :
    NamesFrom s (s.readVer x ver path) := by
  unfold State.readVer
  dsimp only
  split
  · exact refl _
  · split
    · exact alias _ _ _ _
    · exact value _ h _ _

theorem readInto (s : State σ) {x : String} (h : Unlike x) (root : String) (path : SPath) :
    NamesFrom s (s.readInto x root path) := by
  unfold State.readInto
  split
  · split
    · exact readVer _ h _ _
    · split
      · exact value _ h _ _
      · exact refl _
  · exact refl _

theorem addSame (s : State σ) {x : String} (h : Unlike x) (sv : SVal) (ty : σ.Ty) :
    NamesFrom s (s.addSame x sv ty) := by
  unfold State.addSame
  split
  · exact alias _ _ _ _
  · exact value _ h _ _

theorem place (s : State σ) {x : String} (h : Unlike x) (root : String) (path : SPath) :
    NamesFrom s (s.readPlace x root path) := by
  unfold State.readPlace
  split
  · exact readInto _ h _ _
  · split
    · exact value _ h _ _
    · exact refl _

theorem readThrough (s : State σ) {x : String} (h : Unlike x) (ref : String) (path : SPath) :
    NamesFrom s (s.readThrough x ref path) := by
  unfold State.readThrough
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first | exact refl _ | exact readVer _ h _ _ | exact alias _ _ _ _ | exact value _ h _ _

theorem measured (s : State σ) {x : String} (h : Unlike x) (root : String) (path : SPath) (m : String) :
    NamesFrom s (s.readMeasured x root path m) := by
  unfold State.readMeasured
  split
  · exact place _ h _ _
  · split
    · exact refl _
    · split
      · exact refl _
      · dsimp only
        split
        · exact same (alias_nodes _ _ _)
        · exact node _ h _ _

theorem measuredThrough (s : State σ) {x : String} (h : Unlike x) (ref : String) (path : SPath) (m : String) :
    NamesFrom s (s.readMeasuredThrough x ref path m) := by
  unfold State.readMeasuredThrough
  split
  · exact readThrough _ h _ _
  · split
    · exact refl _
    · split
      · exact same (alias_nodes _ _ _)
      · exact node _ h _ _

theorem measure (s : State σ) {name : String} (h : Unlike name) (x m : String) :
    NamesFrom s (s.measureOf name x m) := by
  unfold State.measureOf
  dsimp only
  split
  · refine (addSame s h (.measure (s.canon x) m) (σ.int 64 false)).over ?_
    refine foldl_preserves State.nodes ?_ _ _
    rintro st ⟨_, _⟩
    exact addFact_nodes _ _ _ _ _
  · exact refl _

theorem measureRead (s : State σ) {name : String} (h : Unlike name) (x m : String) (linked : Bool)
    (base : String := s.canon x) : NamesFrom s (s.measureRead name x m linked base) := by
  unfold State.measureRead
  dsimp only
  split
  · refine (value s h (.measure base m) (σ.int 64 false)).over ?_
    refine foldl_preserves State.nodes ?_ _ _
    rintro st ⟨_, _⟩
    exact addFact_nodes _ _ _ _ _
  · exact refl _

theorem range (s : State σ) {name len : String} (h : Unlike name) (h' : Unlike len) (ts : List RefTarget)
    (ty : σ.Ty) (extent : Term) :
    NamesFrom s (((s.addValue name (.ref ts) ty).addValue len (.extent name) (σ.int 64 false)).addFact
      s!"{name}:formation" [] (.rel (.cmp .eq (.name len) extent)) .formation) :=
  ((value s h (.ref ts) ty).trans (value _ h' (.extent name) (σ.int 64 false))).over (addFact_nodes _ _ _ _ _)

/-! ## The reads of a clause -/

theorem lengthNode (s : State σ) (ref : String) : NamesFrom s (s.lengthNode ref).1 := by
  unfold State.lengthNode
  dsimp only
  split
  · exact refl _
  · exact node _ (unused _ (Unlike.append (x := "length ") ⟨'l', by decide, by decide⟩ _) _) _ _

theorem guard (s : State σ) (ts : List RefTarget) (src : Option String) : NamesFrom s (s.guardRead ts src).1 := by
  unfold State.guardRead
  split
  · exact refl _
  · exact refl _
  · exact node _ (unused _ (Unlike.append (x := "guarded ") ⟨'g', by decide, by decide⟩ _) _) _ _

theorem leg (s : State σ) (m : ReadMap) (x ref : String) (t : RefTarget) (target : σ.Ty)
    (atEntry activation : Bool) (ver : String) {name : String} (h : Unlike name) :
    NamesFrom s (s.mapLeg m x ref t target atEntry activation ver name).1 := by
  unfold State.mapLeg
  dsimp only
  split
  · exact refl _
  split
  · exact refl _
  split
  · exact node _ (unused _ (h.after "observation ") _) _ _
  split
  · exact node _ (unused _ (h.after "projection ") _) _ _
  split
  · exact node _ (unused _ (h.after "slot ") _) _ _
  split
  · exact node _ (unused _ (h.after "slot ") _) _ _
  split
  · exact node _ (unused _ (h.after "selection ") _) _ _
  · refine readVer _ ?_ _ _
    split
    · exact readKey _ _ _
    · exact unused _ h _

theorem selections (s : State σ) (m : ReadMap) (x ref : String) (t : RefTarget)
    (entry : Option (String × String)) {name : String} (activation : Bool) (h : Unlike name)
    (h' : ∀ e, entry = some e → Unlike e.2) :
    NamesFrom s (s.mapSelections m x ref t entry name activation).1 := by
  cases hv : s.rootVer t.root with
  | none =>
    unfold State.mapSelections
    rw [hv]
    exact refl _
  | some ver =>
    cases hr : (s.tyOf (s.canon ref)).bind σ.referent with
    | none =>
      unfold State.mapSelections
      rw [hv, hr]
      exact refl _
    | some target =>
      have now := leg s m x ref t target false activation ver h
      generalize e1 : s.mapLeg m x ref t target false activation ver name = r1 at now
      have initial : NamesFrom r1.1 (Extend.entryLeg r1.1 r1.2.1 x ref t target entry activation).1 := by
        cases entry with
        | none => exact refl _
        | some pair => exact leg _ _ _ _ _ _ true activation pair.1 (h' pair rfl)
      generalize e2 : Extend.entryLeg r1.1 r1.2.1 x ref t target entry activation = r2 at initial
      have len : NamesFrom r2.1 (Extend.capturedLength r2.1 ref t r1.2.2 r2.2.2).1 := by
        unfold Extend.capturedLength
        split
        · exact refl _
        · unfold lengthRead
          exact (lengthNode r2.1 ref).over (addTypeFacts_nodes _ _ _ _)
      generalize e3 : Extend.capturedLength r2.1 ref t r1.2.2 r2.2.2 = r3 at len
      rw [(Extend.mapSelections_eq hv hr e1 e2 e3 rfl rfl rfl).1]
      exact ((now.trans initial).trans len).trans (((guard _ _ _).trans (guard _ _ _)).trans (guard _ _ _))

private theorem alternative (s : State σ) (ts : List RefTarget) (x ref : String) (ty : σ.Ty)
    (ev : String → Option String) (acc : State σ × ReadMap) (atEntry : Bool) :
    NamesFrom acc.1 (alternativeStep s ts x ref ty ev acc atEntry).1 := by
  obtain ⟨a, m⟩ := acc
  unfold alternativeStep
  dsimp only
  split <;> split
  all_goals first
    | exact refl _
    | exact node _ (unused _ (Unlike.append (x := "observation ") ⟨'v', by decide, by decide⟩ _) _) _ _

theorem alternatives (s : State σ) (m : ReadMap) (x ref : String) (ev : String → Option String) :
    NamesFrom s (s.mapAlternatives m x ref ev).1 := by
  have len (ts : List RefTarget) (isRange : Bool) (r : State σ × ReadMap) :
      NamesFrom r.1 (Extend.alternativeLength x ref ts isRange r).1 := by
    obtain ⟨a, b⟩ := r
    unfold Extend.alternativeLength
    dsimp only
    split
    · exact refl _
    · exact (lengthNode _ _).trans (guard _ _ _)
  rw [Extend.mapAlternatives_eq]
  split
  · exact refl _
  split
  · exact refl _
  · dsimp only
    refine NamesFrom.trans ?_ (len _ _ _)
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil]
    exact (alternative _ _ _ _ _ _ _ false).trans (alternative _ _ _ _ _ _ _ true)

private theorem name_step (ev : String → Option String) (acc : State σ × ReadMap) (x : String) :
    NamesFrom acc.1 (Extend.nameStep ev acc x).1 := by
  obtain ⟨s, m⟩ := acc
  unfold Extend.nameStep
  dsimp only
  cases s.names.lookup x with
  | none => exact refl _
  | some r =>
    dsimp only
    cases s.rootVer r with
    | none => exact refl _
    | some ver =>
      dsimp only
      split
      · exact refl _
      · refine (readInto s (readKey s ver []) r []).trans ?_
        split
        · split
          · refine selections _ _ _ _ _ _ _ (versionRead _ _) fun e found => ?_
            obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 found
            exact versionRead _ _
          · exact refl _
        · exact alternatives _ _ _ _ _

theorem valuesFor (s : State σ) (xs : List String) (ev : String → Option String)
    (requests : Option (List ReadUse)) : NamesFrom s (s.valuesFor xs ev requests).1 := by
  rw [Extend.valuesFor_eq]
  exact folded Prod.fst (Extend.nameStep ev) (name_step ev) xs.eraseDups (s, _)

theorem mapped (s : State σ) (id : String) (body : Stated) (m : ReadMap) (src : FactSource)
    (route : Option (String × String)) : NamesFrom s (s.addMapped id body m src route) :=
  same (addMapped_nodes_eq _ _ _ _ _ _)

theorem localInvariant (derive : State σ → Obligation → Bool) (s : State σ) (inv : LocalInvariant)
    (site : String) : NamesFrom s (State.localInvariant derive s inv site) := by
  unfold State.localInvariant
  split
  · let body := Stated.rel inv.rel
    let r := s.valuesFor body.names (requests := some body.readUses)
    exact (valuesFor s body.names (fun _ => none) (some body.readUses)).trans
      (mapped r.1 site body r.2 .invariant none)
  · exact refl _

/-! ## The entry -/

private theorem roots (sig : EntrySig σ) : NamesFrom ({} : State σ) (entryRoots σ sig) := by
  unfold entryRoots
  refine fold _ ?_ _
  rintro s ⟨x, ty, isRef⟩ _
  dsimp only
  split
  · split
    · next rty _ =>
      have first := rooted s (entryVersion (referentName x)) (.ver .base) rty (referentName x)
        (entryVerName (referentName x))
      have capture : Unlike (formalReads σ sig x).capture :=
        Unlike.append (x := "&") ⟨'&', by decide, by decide⟩ x
      exact (first.trans (value _ capture _ _)).trans (node _ (entryVersion x) _ _)
    · exact refl _
  · exact node _ (entryVersion x) _ _

private theorem clauses (s : State σ) (m : ReadMap) (ls : List Stated) (id : Nat → String) :
    NamesFrom s (ls.zipIdx.foldl (fun st (body, i) => st.addMapped (id i) body m .entry) s) :=
  fold _ (fun _ ⟨_, _⟩ _ => mapped _ _ _ _ _ _) _

theorem entry (sig : EntrySig σ) : NamesFrom ({} : State σ) (stateAtEntry σ sig) := by
  let s := entryRoots σ sig
  let uses := entryUses σ sig
  let names := ((entryClauses σ sig).flatMap Stated.names ++ uses.map (·.root)).eraseDups
  let r := s.valuesFor names s.rootVer (some uses)
  have reads := (roots sig).trans (valuesFor s names s.rootVer (some uses))
  have req := reads.trans (clauses r.1 r.2 sig.contract.requires (fun i => s!"entry requirement {i}"))
  exact req.trans (clauses _ r.2 (entryInvariants σ sig) (fun i => s!"entry invariant {i}"))

/-! ## The acts -/

private theorem constantRead (s : State σ) {name : String} (h : Unlike name) (c : String) :
    NamesFrom s (s.constRead name c) := by
  have root : NamesFrom s (s.constRoot c) := by
    unfold State.constRoot
    dsimp only
    split
    · exact rooted _ (Unlike.append (x := "K ") ⟨'K', by decide, by decide⟩ c) _ _ _ _
    · exact refl _
  have read := root.trans (readInto (s.constRoot c) h (State.constRootName c) [])
  unfold State.constRead
  dsimp only
  split
  · exact read.over ((addFact_nodes _ _ _ _ _).trans (addFact_nodes _ _ _ _ _))
  · exact read

private theorem formed (s : State σ) {name : String} (h : Unlike name) (root : String) (path : SPath) (ty : σ.Ty)
    (extent : Option Term) : NamesFrom s (s.formRef name root path ty extent) := by
  have chosen : Unlike (s.formationTarget name) := unused s (h.after "target ") [name]
  unfold State.formRef
  cases s.rootVer root with
  | none => exact refl _
  | some ver =>
    cases extent with
    | none => exact value _ h _ _
    | some e =>
      exact (((value s h _ ty).trans (place _ chosen root path)).trans
        (measureRead _ (unused _ (h.after "length ") _) _ "len" _)).over (addFact_nodes _ _ _ _ _)

theorem through (s : State σ) (ref : String) (targets : List RefTarget) (path : SPath) (w : WriteKind)
    {ver : String} (h : Unlike ver) (region : State.ThroughSource) :
    NamesFrom s (s.writeThrough ref targets path w ver region) := by
  unfold State.writeThrough
  refine fold _ ?_ _
  rintro s ⟨t, i⟩ _
  dsimp only
  cases s.rootVer t.root with
  | none => exact refl _
  | some old =>
    dsimp only
    cases s.tyOf old with
    | none => exact refl _
    | some ty =>
      exact (node _ ((h.append "#").append (toString i)) _ _).trans
        (rooted _ ((h.append "?").append (toString i)) _ _ _ _)

private theorem arm (s : State σ) (x : String) (arms : List ArmPattern) (k : Nat) (site : String) :
    NamesFrom s (s.arm x arms k site) := by
  unfold State.arm
  dsimp only
  split
  · exact same (addFact_nodes _ _ _ _ _)
  · exact same (addFact_nodes _ _ _ _ _)
  · refine fold _ ?_ _
    rintro s ⟨p, i⟩ _
    cases p with
    | variant v => exact same (addFact_nodes _ _ _ _ _)
    | literal t => exact same (addFact_nodes _ _ _ _ _)
    | other => exact refl _
  · exact refl _

private theorem atomic (s : State σ) (root : String) {ver : String} (h : Unlike ver) (ty : σ.Ty) (site : String) :
    NamesFrom s (s.atomicEntry root ver ty site) := by
  have version : NamesFrom s { (s.addNode ver (.ver .base) ty).setRoot root ver with
      known := ((s.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) } :=
    node s h (.ver .base) ty
  unfold State.atomicEntry
  dsimp only
  refine (version.trans (readInto _ (versionRead ver []) root [])).trans (fold _ ?_ _)
  rintro s ⟨c, i⟩ _
  dsimp only
  split
  · exact same (addRead_nodes_eq _ _ _ _ _ _)
  · exact refl _

private theorem binder (s : State σ) (x upper : String) (inside : Bool) (site : String) :
    NamesFrom s (s.binderEdge x upper inside site) := by
  unfold State.binderEdge
  dsimp only
  have read := valuesFor s [x, upper] (fun _ => none) (some [])
  split
  · exact read.over (addFact_nodes _ _ _ _ _)
  · exact read

private theorem declared (s : State σ) (x root v : String) {ver : String} (h : Unlike ver) :
    NamesFrom s (s.declare x root v ver) := by
  unfold State.declare
  dsimp only
  split
  · exact node _ h _ _
  · exact refl _

private theorem written (s : State σ) (root : String) (path : SPath) (w : WriteKind) {ver : String}
    (h : Unlike ver) : NamesFrom s (s.write root path w ver) := by
  unfold State.write
  split
  · split
    · exact rooted _ h _ _ _ _
    · exact refl _
  · exact refl _

private theorem applied (s : State σ) {name : String} (h : Unlike name) (r : String) (args : List String)
    (ty : σ.Ty) : NamesFrom s (s.applyRow name r args ty) := by
  unfold State.applyRow
  dsimp only
  split
  · exact same (alias_nodes _ _ _)
  · refine (value s h (.row r (args.map s.canon)) ty).over ?_
    refine foldl_preserves State.nodes ?_ _ _
    rintro st ⟨_, _⟩
    exact addFact_nodes _ _ _ _ _

/-- What an act adds has a name of the act or of the transfer's own. -/
theorem perform (s : State σ) {a : Act σ} (h : ActNames Unlike a) : NamesFrom s (s.perform a) := by
  cases a with
  | row name r args ty => exact applied s h r args ty
  | lit => exact value s h _ _
  | read => exact place s h _ _
  | readThrough => exact readThrough s h _ _
  | construct => exact value s h _ _
  | measureThrough x ref path m =>
    have h : Unlike x := h
    exact (measuredThrough s (unused s (h.after "measured ") [x]) ref path m).trans (measure _ h _ m)
  | measureAt x root path m =>
    have h : Unlike x := h
    exact (measured s (unused s (h.after "measured ") [x]) root path m).trans (measure _ h _ m)
  | lengthOf => exact addSame s h _ _
  | constant => exact constantRead s h _
  | own => exact value s h _ _
  | form => exact formed s h _ _ _ _
  | formRange name len root path ty sel e =>
    change NamesFrom s (s.formRange name len root path ty sel (s.canonTerm e))
    unfold State.formRange
    cases s.rootVer root with
    | none => exact refl _
    | some => exact range s h.1 h.2 _ _ _
  | refPart => exact value s h _ _
  | slice => exact range s h.1 h.2 _ _ _
  | entries => exact range s h.1 h.2 _ _ _
  | declare => exact declared s _ _ _ h
  | write => exact written s _ _ _ h
  | through => exact through s _ _ _ _ h _
  | branch => exact same (addFact_nodes _ _ _ _ _)
  | arm => exact arm s _ _ _ _
  | atomic => exact atomic s _ h _ _
  | binder => exact binder s _ _ _ _
  | leave => exact same rfl

/-! ## Joins -/

theorem prefixed {j x : String} (h : Unlike j) (begins : CallReads.Prefixed j x) : Unlike x := by
  obtain ⟨c, here, no⟩ := h
  refine ⟨c, List.IsPrefix.subset (show (j ++ " ").toList <+: x.toList from begins) ?_, no⟩
  rw [String.toList_append]
  exact List.mem_append_left _ here

private theorem parts (fork : State σ) (rem : List (Nat × State σ)) (s : State σ) (ver : JoinedVer σ) :
    NamesFrom s (verParts σ fork rem s ver) := by
  have placed : NamesFrom s (verPlaced rem s ver).1 := by
    unfold verPlaced
    refine folded Prod.fst (placePart ver.1) ?_ _ (s, [])
    intro a k
    unfold placePart
    dsimp only
    repeat' split
    all_goals first
      | exact refl _
      | exact node _ (unused _ (Unlike.after (x := " part") ⟨'p', by decide, by decide⟩ _) _) _ _
  unfold verParts
  split
  · exact refl _
  · exact placed.over (foldl_preserves State.nodes (fun _ _ => addRead_nodes_eq _ _ _ _ _ _) _ _)

/-- A node of a join is one of the fork's or of an input's, or the join's own. -/
theorem joined {j : String} (h : Unlike j) (fork : State σ) (inputs : List (State σ)) :
    ∀ n ∈ (join σ j fork inputs).nodes, n ∈ fork.nodes ∨ (∃ s ∈ inputs, n ∈ s.nodes) ∨ Unlike n.name := by
  intro n mem
  rcases folded id (verParts σ fork (joinRemaining σ inputs)) (parts fork (joinRemaining σ inputs))
    (joinedVers j (joinWhole σ j fork inputs)) (joinWhole σ j fork inputs) n mem with mem | mem
  · have mem : n ∈ (joinWhole σ j fork inputs).nodes := mem
    cases live : liveInputs σ inputs with
    | nil =>
      simp only [joinWhole, live] at mem
      exact .inl mem
    | cons p rest =>
      obtain ⟨k, first⟩ := p
      have stages : joinWhole σ j fork inputs =
          if (joinRemaining σ inputs).isEmpty then (JoinStages.placesOf j fork inputs first).1
          else joinBounds σ j fork (joinRemaining σ inputs) (JoinStages.placesOf j fork inputs first).2.1
            (JoinStages.placesOf j fork inputs first).2.2 (JoinStages.placesOf j fork inputs first).1 := by
        simp only [joinWhole, JoinStages.placesOf, JoinStages.versionsOf, live]
      rcases (JoinStages.join_grows_at stages).2.2.1 n mem with mem | new
      · rcases JoinStages.joinVersions_newNamed j inputs _ _ n mem with mem | new
        · rcases JoinStages.mem_unionNodes mem with mem | mem
          · exact .inl mem
          · exact .inr (.inl mem)
        · exact .inr (.inr (prefixed h new))
      · exact .inr (.inr (prefixed h new))
  · exact .inr (.inr mem)

/-! ## Loop headers -/

private theorem index_names {h : HeaderInfo} (named : Unlike h.name) : ∀ x ∈ h.indices, Unlike x := by
  intro x mem
  unfold HeaderInfo.indices at mem
  obtain ⟨⟨r, ls⟩, _, mem⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 mem)
  obtain ⟨l, _, mem⟩ := List.mem_flatMap.1 mem
  rw [SavedPaths.indexPath_named] at mem
  obtain ⟨c, tail, _, eq⟩ := SavedPaths.named_extends _ _ x mem
  obtain ⟨d, here, no⟩ : Unlike (SavedPaths.nameBase h r l.root) :=
    (((named.append " index ").append _).append "@").append _
  exact ⟨d, by rw [eq]; exact List.mem_append_left _ here, no⟩

private theorem overlaid (s : State σ) {h : HeaderInfo} (named : Unlike h.name) :
    NamesFrom s (headerBases s h) := by
  unfold headerBases
  dsimp only
  refine NamesFrom.trans ?_ (fold _ ?_ _)
  · refine fold _ ?_ _
    intro s r _
    split
    · split
      · exact rooted _ ((named.append " ").append r) _ _ _ _
      · exact refl _
    · exact refl _
  · intro s key mem
    exact node _ (index_names named key mem) _ _

private theorem choice_named {h : HeaderInfo} (named : Unlike h.name) (r root : String) (number : Bool) :
    Unlike (h.choiceName r root number) := by
  unfold HeaderInfo.choiceName
  exact (((named.append _).append _).append _).append _

private theorem summarized (s : State σ) {h : HeaderInfo} (named : Unlike h.name) :
    NamesFrom s (headerSummaries s h) := by
  unfold headerSummaries
  dsimp only
  refine (overlaid s named).trans (fold _ ?_ _)
  rintro s ⟨r, ts⟩ _
  dsimp only
  split
  · refine ((fold _ ?_ _).trans (value _ (((named.append " ").append r).append " summary") _ _)).trans
      (rooted _ ((named.append " ").append r) _ _ _ _)
    intro s key mem
    unfold HeaderInfo.choiceNames at mem
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 mem
    exact node _ (choice_named named r l.root l.numbered) _ _
  · exact refl _

private theorem counted (s : State σ) (derive : State σ → Obligation → Bool) {h : HeaderInfo}
    (named : HeaderNamed h.name h.counted) : NamesFrom (headerSummaries s h) (headerValues σ derive s h) := by
  unfold headerValues
  dsimp only
  cases found : h.counted with
  | none => exact refl _
  | some b =>
    obtain ⟨value_, ver_⟩ := named.2 b found
    dsimp only
    have old := valuesFor (headerSummaries s h) [b.lower, b.upper] (fun _ => none) (some [])
    generalize (headerSummaries s h).valuesFor [b.lower, b.upper] (fun _ => none) (some []) = pair at old ⊢
    obtain ⟨u, m⟩ := pair
    dsimp only at old ⊢
    split
    · split
      · next ty _ =>
        let z := ((u.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).setRoot b.root b.ver
        have both : NamesFrom (headerSummaries s h)
            { z with names := (b.name, b.root) :: z.names.filter (·.1 != b.name) } :=
          (old.trans (value u value_ .own ty)).trans (node _ ver_ (.ver (.value b.value)) ty)
        split
        · exact both.over ((addFact_nodes _ _ _ _ _).trans (addFact_nodes _ _ _ _ _))
        · exact both.over (addFact_nodes _ _ _ _ _)
      · exact old
    · exact old

theorem header (derive : State σ → Obligation → Bool) (s : State σ) {h : HeaderInfo}
    (named : HeaderNamed h.name h.counted) : NamesFrom s (header σ derive s h) := by
  have before := (summarized s named.1).trans (counted s derive named)
  unfold Kernel.header
  dsimp only
  split
  · have read := valuesFor (headerValues σ derive s h)
      ((h.invariants.map HeaderInvariant.stated).flatMap Stated.names).eraseDups (fun _ => none)
      (some ((h.invariants.map HeaderInvariant.stated).flatMap Stated.readUses))
    generalize (headerValues σ derive s h).valuesFor
      ((h.invariants.map HeaderInvariant.stated).flatMap Stated.names).eraseDups (fun _ => none)
      (some ((h.invariants.map HeaderInvariant.stated).flatMap Stated.readUses)) = pair at read ⊢
    obtain ⟨u, m⟩ := pair
    dsimp only at read ⊢
    refine (before.trans read).trans (fold _ ?_ _)
    rintro s ⟨body, i⟩ _
    exact mapped _ _ _ _ _ _
  · exact before

/-! ## Calls -/

private theorem effects (s : State σ) (info : CallInfo σ) : NamesFrom s (callWritten σ s info) := by
  unfold callWritten
  dsimp only
  refine fold _ ?_ _
  rintro s ⟨⟨r, row⟩, i⟩ _
  have name : Unlike (info.writeName i) :=
    (Unlike.after (x := " write ") ⟨'w', by decide, by decide⟩ info.site).append (toString i)
  exact through _ _ _ _ _ name _

private theorem stored (s : State σ) (info : CallInfo σ) : NamesFrom s (callValued σ s info) := by
  unfold callValued
  split
  · refine (effects s info).trans (fold _ ?_ _)
    intro s x _
    have name : Unlike s!"{info.site} row {x.1}" :=
      (Unlike.after (x := " row ") ⟨'w', by decide, by decide⟩ info.site).append (toString x.1)
    unfold storedStep
    split
    · split
      · exact rooted _ (unused _ name _) _ _ _ _
      · exact refl _
    · exact refl _
  · exact effects s info

private theorem readBack (s : State σ) {info : CallInfo σ} (h : Unlike info.result) :
    NamesFrom s (callReadMap σ s info).1 := by
  unfold callReadMap
  dsimp only
  refine ((stored s info).trans (value _ h _ _)).trans (folded Prod.fst _ ?_ _ (_, _))
  rintro ⟨u, m⟩ ⟨p, r⟩
  have old : Unlike s!"{info.site} {p}^ at entry" :=
    Unlike.after (x := "^ at entry") ⟨'a', by decide, by decide⟩ _
  have new : Unlike s!"{info.site} {p}^ at the exit" :=
    Unlike.after (x := "^ at the exit") ⟨'a', by decide, by decide⟩ _
  dsimp only
  split
  · exact refl _
  · split
    · refine selections _ _ _ _ _ _ _ new fun e found => ?_
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 found
      exact old
    · exact alternatives _ _ _ _ _

private theorem privateName (s : State σ) {hint : String} (h : Unlike hint) (kind : NodeKind) (ty : σ.Ty) :
    NamesFrom s (s.privateNode hint kind ty).1 := by
  unfold State.privateNode
  split
  · exact refl _
  · exact node s (unused s h _) kind ty

private theorem checkedNames {versions : String → Option String} {ref actual label k : String} {suffix : SPath}
    (made : s.checkedBase versions ref actual suffix label = some (t, k)) : NamesFrom s t := by
  unfold State.checkedBase at made
  obtain ⟨⟨ty, sv⟩, _, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨base, _, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp made
  let path := suffix.canonical s.canon
  let sel := s.privateOperand ("selected for " ++ actual) sv ty
  have first : NamesFrom s sel.1 :=
    privateName s (Unlike.append (x := "selected for ") ⟨'s', by decide, by decide⟩ actual) (.val sv) ty
  let obs := if path.isEmpty then (sel.1, actual) else
    let (u, ver) := sel.1.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
    u.privateOperand ("part of " ++ actual) (.read ver path) ty
  have middle : NamesFrom sel.1 obs.1 := by
    unfold obs
    split
    · exact refl _
    · let snap := sel.1.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
      exact (privateName sel.1 (Unlike.append (x := "snapshot of ") ⟨'s', by decide, by decide⟩ actual)
        (.ver (.value actual)) base).trans
        (privateName snap.1 (Unlike.append (x := "part of ") ⟨'p', by decide, by decide⟩ actual)
          (.val (.read snap.2 path)) ty)
  have out : obs.1.privateNode ("checked " ++ label ++ " of " ++ actual)
      (.val (.checkedMeasure obs.2 sel.2 label)) ty = (t, k) := Option.some.inj result
  have last := privateName obs.1
    (((Unlike.append (x := "checked ") ⟨'c', by decide, by decide⟩ label).append " of ").append actual)
    (.val (.checkedMeasure obs.2 sel.2 label)) ty
  rw [out] at last
  exact first.trans (middle.trans last)

private theorem prepared (s : State σ) (m : ReadMap) (versions : String → Option String) (uses : List ReadUse) :
    NamesFrom s (ContractMeasures.prepare s m versions uses).1 := by
  refine folded Prod.fst (ContractMeasures.step m versions) ?_ uses (s, [])
  intro acc u
  unfold ContractMeasures.step
  cases made : ContractMeasures.prepareOne acc.1 m versions u with
  | none => exact refl _
  | some pair =>
    obtain ⟨st, b⟩ := pair
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, checked⟩ := ContractMeasures.prepareOne_spec made
    exact checkedNames checked

private theorem post (s : State σ) (bs : List ContractMeasures.Binding) (id : String) (body : Stated)
    (m : ReadMap) (route : Option (String × String)) :
    NamesFrom s (ContractMeasures.addPost s bs id body m route) := by
  unfold ContractMeasures.addPost
  split
  · exact same (addRead_nodes_eq _ _ _ _ _ _)
  · exact refl _

theorem callContinuation (s : State σ) {info : CallInfo σ} (h : Unlike info.result) :
    NamesFrom s (callContinuation σ s info) := by
  have read := readBack s h
  unfold Kernel.callContinuation
  generalize callReadMap σ s info = pair at read ⊢
  obtain ⟨u, m⟩ := pair
  dsimp only at read ⊢
  unfold ContractMeasures.posts
  refine ((read.trans (prepared u m s.rootVer (info.returnClauses.flatMap fun p => p.1.readUses))).trans
    (fold _ ?_ _)).trans (fold _ ?_ _)
  · rintro s ⟨e, k⟩ _
    exact post _ _ _ _ _ _
  · rintro s ⟨body, k⟩ _
    exact post _ _ _ _ _ _

/-! ## The measures a state's facts read -/

private theorem measuresRead : ∀ (n : Nat) (todo : List (String × String)) (s : State σ),
    NamesFrom s (State.measuresRead n todo s)
  | 0, todo, s => by
    unfold State.measuresRead
    exact refl _
  | n + 1, [], s => by
    unfold State.measuresRead
    exact refl _
  | n + 1, (y, m) :: todo, s => by
    unfold State.measuresRead
    dsimp only
    split
    · exact (measureRead _ (unused _ (Unlike.append (x := "measure ") ⟨'m', by decide, by decide⟩ _) _) y m true (s.scalarBase y m)).trans
        (measuresRead n _ _)
    · exact measuresRead n _ _

private theorem restated (s : State σ) : s.measuresRestated.nodes = s.nodes := by
  unfold State.measuresRestated
  refine foldl_preserves State.nodes ?_ _ _
  intro acc f
  dsimp only
  split
  · split
    · exact addFact_nodes _ _ _ _ _
    · rfl
  · rfl

theorem readMeasures (s : State σ) : NamesFrom s s.readMeasures := by
  unfold State.readMeasures
  split
  · exact refl _
  · exact (measuresRead _ _ s).over (restated _)

#print axioms perform
#print axioms joined
#print axioms header
#print axioms callContinuation
#print axioms readMeasures

end NamesFrom

/-- The names of a point's transfer beside its acts: a join's, which begins with
no program point, a header's and its counted binder's, and a call's result. -/
def TransferNamed {P : Type} : Into σ P → Prop
  | .entry _ | .step .. | .invariant .. => True
  | .join j _ _ => Unlike j ∧ Worded j
  | .header _ _ h => HeaderNamed h.name h.counted
  | .continuation _ _ info _ => Unlike info.result

end Kernel.StateProof
