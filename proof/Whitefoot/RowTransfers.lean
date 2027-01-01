module

public import Whitefoot.QuotientPublication
public import Whitefoot.StateProof.Extend.Checked

/-! # Only an operation introduces a row fact [STATE-2]

Every other act of a site gives facts of its own sources. A row fact after
such an act was there before it. An operation adds, in its ordinary act,
equations with affine expressions alone. -/

@[expose] public section


namespace Kernel.QuotientProof

open StateProof

variable {σ : StateSetting}

namespace RowsFrom

theorem fact (s : State σ) (id : String) (c : Cond) (body : Stated) (src : FactSource) (other : src ≠ .row)
    (route : Option (String × String) := none) : RowsFrom s (s.addFact id c body src route) := by
  intro g mem row
  rcases added mem with old | rfl
  · exact old
  · exact False.elim (other row)

theorem readRow (s : State σ) (id : String) (c : Cond) (body : Stated) (src : FactSource) (other : src ≠ .row)
    (route : Option (String × String) := none) : RowsFrom s (s.addRead id c body src route) := by
  unfold State.addRead
  split
  · exact fact s id c body src other route
  · exact refl _

theorem fold {α : Type} {step : State σ → α → State σ} (each : ∀ s x, RowsFrom s (step s x)) (xs : List α)
    (s : State σ) : RowsFrom s (xs.foldl step s) := by
  induction xs generalizing s with
  | nil => exact refl _
  | cons x xs ih => exact (each s x).trans (ih _)

private theorem constant (s : State σ) (name c : String) : RowsFrom s (s.constRead name c) := by
  have root : RowsFrom s (s.constRoot c) := by
    unfold State.constRoot
    dsimp only
    split
    · exact same (addNode_facts _ _ _ _)
    · exact refl _
  have read := root.trans (readInto (s.constRoot c) name (State.constRootName c) [])
  unfold State.constRead
  dsimp only
  split
  · exact (read.trans (fact _ _ _ _ _ (by decide))).trans (fact _ _ _ _ _ (by decide))
  · exact read

private theorem formed (s : State σ) (name root : String) (path : SPath) (ty : σ.Ty) (extent : Option Term) :
    RowsFrom s (s.formRef name root path ty extent) := by
  unfold State.formRef
  cases s.rootVer root with
  | none => exact refl _
  | some ver =>
    cases extent with
    | none => exact value _ _ _ _
    | some e =>
      intro g mem row
      rcases added mem with old | rfl
      · exact value s name _ ty g (place _ _ _ _ g (before_measure_read row old) row) row
      · cases row

private theorem through (s : State σ) (ref : String) (targets : List RefTarget) (path : SPath) (w : WriteKind)
    (ver : String) (region : State.ThroughSource) : RowsFrom s (s.writeThrough ref targets path w ver region) := by
  unfold State.writeThrough
  refine fold ?_ _ _
  rintro s ⟨t, i⟩
  dsimp only
  cases s.rootVer t.root with
  | none => exact refl _
  | some old =>
    dsimp only
    cases s.tyOf old with
    | none => exact refl _
    | some ty => exact same ((addNode_facts _ _ _ _).trans (addNode_facts _ _ _ _))

private theorem arm (s : State σ) (x : String) (arms : List ArmPattern) (k : Nat) (site : String) :
    RowsFrom s (s.arm x arms k site) := by
  unfold State.arm
  dsimp only
  split
  · exact fact _ _ _ _ _ (by decide)
  · exact fact _ _ _ _ _ (by decide)
  · refine fold ?_ _ _
    rintro s ⟨p, i⟩
    cases p with
    | variant v => exact fact _ _ _ _ _ (by decide)
    | literal t => exact fact _ _ _ _ _ (by decide)
    | other => exact refl _
  · exact refl _

private theorem atomic (s : State σ) (root ver : String) (ty : σ.Ty) (site : String) :
    RowsFrom s (s.atomicEntry root ver ty site) := by
  unfold State.atomicEntry
  dsimp only
  refine RowsFrom.trans ?_ (fold ?_ _ _)
  · refine RowsFrom.trans (t := { (s.addNode ver (.ver .base) ty).setRoot root ver with
      known := ((s.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) }) ?_ (readInto _ _ _ _)
    exact same (addNode_facts _ _ _ _)
  · rintro s ⟨c, i⟩
    dsimp only
    split
    · exact readRow _ _ _ _ _ (by decide)
    · exact refl _

private theorem binder (s : State σ) (x upper : String) (inside : Bool) (site : String) :
    RowsFrom s (s.binderEdge x upper inside site) := by
  unfold State.binderEdge
  dsimp only
  have read := valuesFor s [x, upper] (fun _ => none) (some [])
  split
  · exact read.trans (fact _ _ _ _ _ (by decide))
  · exact read

private theorem declared (s : State σ) (x root v ver : String) : RowsFrom s (s.declare x root v ver) := by
  unfold State.declare
  dsimp only
  split
  · exact same (addNode_facts _ _ _ _)
  · exact refl _

/-- An ordinary act that is no operation leaves the row facts as they were. -/
theorem perform (s : State σ) (a : Act σ) (other : ∀ name r args ty, a ≠ .row name r args ty) :
    RowsFrom s (s.perform a) := by
  cases a with
  | row name r args ty => exact False.elim (other name r args ty rfl)
  | lit => exact value _ _ _ _
  | read => exact place _ _ _ _
  | readThrough => exact readThrough _ _ _ _
  | construct => exact value _ _ _ _
  | measureThrough x ref path m =>
    exact (measuredThrough s (s.measuredName x) ref path m).trans (measure _ x (s.measuredName x) m)
  | measureAt x root path m =>
    exact (measured s (s.measuredName x) root path m).trans (measure _ x (s.measuredName x) m)
  | lengthOf => exact addSame _ _ _ _
  | constant => exact constant _ _ _
  | own => exact value _ _ _ _
  | form => exact formed _ _ _ _ _ _
  | formRange name len root path ty sel e =>
    change RowsFrom s (s.formRange name len root path ty sel (s.canonTerm e))
    unfold State.formRange
    cases s.rootVer root with
    | none => exact refl _
    | some => exact range _ _ _ _ _ _
  | refPart => exact value _ _ _ _
  | slice => exact range _ _ _ _ _ _
  | entries => exact range _ _ _ _ _ _
  | declare => exact declared _ _ _ _ _
  | write => exact write _ _ _ _ _
  | through => exact through _ _ _ _ _ _ _
  | branch => exact fact _ _ _ _ _ (by decide)
  | arm => exact arm _ _ _ _ _
  | atomic => exact atomic _ _ _ _ _
  | binder => exact binder _ _ _ _ _
  | leave => exact same rfl

/-! ## Loop headers -/

private theorem overlaid (s : State σ) (h : HeaderInfo) : RowsFrom s (headerBases s h) := by
  unfold headerBases
  dsimp only
  refine RowsFrom.trans ?_ (fold ?_ _ _)
  · refine fold ?_ _ _
    intro s r
    split
    · split
      · exact same (addNode_facts _ _ _ _)
      · exact refl _
    · exact refl _
  · intro s key
    exact same (addNode_facts _ _ _ _)

private theorem summarized (s : State σ) (h : HeaderInfo) : RowsFrom s (headerSummaries s h) := by
  unfold headerSummaries
  dsimp only
  refine (overlaid s h).trans (fold ?_ _ _)
  rintro s ⟨r, ts⟩
  dsimp only
  split
  · intro g mem row
    dsimp only [State.setRoot] at mem
    rw [addNode_facts] at mem
    exact fold (fun s key => same (addNode_facts _ _ _ _)) _ _ g (value _ _ _ _ g mem row) row
  · exact refl _

private theorem counted (s : State σ) (derive : State σ → Obligation → Bool) (h : HeaderInfo) :
    RowsFrom (headerSummaries s h) (headerValues σ derive s h) := by
  unfold headerValues
  dsimp only
  cases h.counted with
  | none => exact refl _
  | some b =>
    dsimp only
    have old := valuesFor (headerSummaries s h) [b.lower, b.upper] (fun _ => none) (some [])
    generalize (headerSummaries s h).valuesFor [b.lower, b.upper] (fun _ => none) (some []) = pair at old ⊢
    obtain ⟨u, m⟩ := pair
    dsimp only at old ⊢
    split
    · split
      · next ty _ =>
        have step := old.trans (value u b.value .own ty)
        let z := ((u.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).setRoot b.root b.ver
        have node : RowsFrom (headerSummaries s h)
            { z with names := (b.name, b.root) :: z.names.filter (·.1 != b.name) } :=
          step.trans (same (addNode_facts _ b.ver (.ver (.value b.value)) ty))
        split
        · exact (node.trans (fact _ _ _ _ _ (by decide))).trans (fact _ _ _ _ _ (by decide))
        · exact node.trans (fact _ _ _ _ _ (by decide))
      · exact old
    · exact old

/-- A loop's header has the row facts of the state on entering the loop. -/
theorem header (derive : State σ → Obligation → Bool) (s : State σ) (h : HeaderInfo) :
    RowsFrom s (header σ derive s h) := by
  have before := (summarized s h).trans (counted s derive h)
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
    refine (before.trans read).trans (fold ?_ _ _)
    rintro s ⟨body, i⟩
    exact mapped _ _ _ _ _ (by decide) _
  · exact before

/-! ## Calls -/

private theorem written (s : State σ) (info : CallInfo σ) : RowsFrom s (callWritten σ s info) := by
  unfold callWritten
  dsimp only
  refine fold ?_ _ _
  rintro s ⟨⟨r, row⟩, i⟩
  exact through _ _ _ _ _ _ _

private theorem valued (s : State σ) (info : CallInfo σ) : RowsFrom s (callValued σ s info) := by
  unfold callValued
  split
  · refine (written s info).trans (fold ?_ _ _)
    intro s x
    unfold storedStep
    split
    · split
      · exact same (addNode_facts _ _ _ _)
      · exact refl _
    · exact refl _
  · exact written s info

private theorem readBack (s : State σ) (info : CallInfo σ) : RowsFrom s (callReadMap σ s info).1 := by
  unfold callReadMap
  dsimp only
  refine ((valued s info).trans (value _ _ _ _)).trans (folded Prod.fst _ ?_ _ (_, _))
  rintro ⟨u, m⟩ ⟨p, r⟩
  dsimp only
  split
  · exact refl _
  · split
    · exact selections _ _ _ _ _ _ _ _
    · exact alternatives _ _ _ _ _

private theorem prepared (s : State σ) (m : ReadMap) (versions : String → Option String) (uses : List ReadUse) :
    RowsFrom s (ContractMeasures.prepare s m versions uses).1 := by
  refine Extend.prepare_rel (R := RowsFrom) refl trans ?_ s m versions uses
  intro st hint kind ty _
  unfold State.privateNode
  split
  · exact refl _
  · exact same (addNode_facts _ _ _ _)

private theorem post (s : State σ) (bs : List ContractMeasures.Binding) (id : String) (body : Stated)
    (m : ReadMap) (route : Option (String × String)) :
    RowsFrom s (ContractMeasures.addPost s bs id body m route) := by
  unfold ContractMeasures.addPost
  split
  · exact readRow _ _ _ _ .call (by decide) _
  · exact refl _

/-- A call's continuation has the row facts of the state before the call. -/
theorem callContinuation (s : State σ) (info : CallInfo σ) : RowsFrom s (callContinuation σ s info) := by
  have read := readBack s info
  unfold Kernel.callContinuation
  generalize callReadMap σ s info = pair at read ⊢
  obtain ⟨u, m⟩ := pair
  dsimp only at read ⊢
  unfold ContractMeasures.posts
  refine ((read.trans (prepared u m s.rootVer (info.returnClauses.flatMap fun p => p.1.readUses))).trans
    (fold ?_ _ _)).trans (fold ?_ _ _)
  · rintro s ⟨e, k⟩
    exact post _ _ _ _ _ _
  · rintro s ⟨body, k⟩
    exact post _ _ _ _ _ _

#print axioms perform
#print axioms header
#print axioms callContinuation

end RowsFrom

private theorem affine {r : String} {xs : List Term} {t : Term} {p : Rel} (mem : p ∈ exactRowFacts r xs t)
    (a : Term) (op : String) (ts : List String) (ys : Terms) : p ≠ .cmp .eq a (.row op ts ys) := by
  unfold exactRowFacts at mem
  split at mem <;> first
    | (cases List.mem_singleton.1 mem
       intro bad
       cases bad)
    | cases mem

/-- The ordinary act of an operation gives no equation with an application. -/
theorem applied_row {src : Source} (st : SiteState src) (name r : String) (args : List String)
    (ty : (siteStateSetting src).Ty) {f : Fact} (source : f.source = .row) {a : Term} {op : String}
    {ts : List String} {xs : Terms} (shape : f.stated = .rel (.cmp .eq a (.row op ts xs)))
    (hit : f ∈ (st.applyRow name r args ty).facts) : f ∈ st.facts := by
  unfold State.applyRow at hit
  dsimp only at hit
  split at hit
  · rwa [alias_facts] at hit
  · refine RowsFrom.value st name (.row r (args.map st.canon)) ty f ?_ source
    have each : ∀ (rels : List (Rel × Nat)) (s : SiteState src),
        (∀ p i, (p, i) ∈ rels → p ≠ .cmp .eq a (.row op ts xs)) →
        f ∈ (rels.foldl (fun s (p, i) => s.addFact s!"{name}:row{i}" [] (.rel p) .row) s).facts → f ∈ s.facts := by
      intro rels
      induction rels with
      | nil => exact fun _ _ mem => mem
      | cons x rels ih =>
        intro s free mem
        have prev := ih _ (fun p i h => free p i (List.mem_cons_of_mem _ h)) mem
        rcases added prev with old | eq
        · exact old
        · rw [eq] at shape
          exact False.elim (free x.1 x.2 List.mem_cons_self (Stated.rel.inj shape))
    refine each _ _ (fun p i h => ?_) hit
    exact affine (r := r) (StateProof.mem_of_mem_zipIdx h) a op ts xs

#print axioms applied_row

end Kernel.QuotientProof
