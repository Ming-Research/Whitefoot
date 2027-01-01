module

public import Whitefoot.SafetyProof.HeaderCopies
public import Whitefoot.OwnProofs.KeptSteps
public import Whitefoot.OwnProofs.ReferenceTracking

/-! # Reading a counted header through the stores at one projection boundary -/

@[expose] public section

namespace Kernel.MemberEntry

variable {m b q : Machine SourcePt} {k : InOrder.Kept}

/-- Only the store of the boundary machine is used. The projection may
have inserted events and may still hold names of earlier iterations. -/
theorem headerGet (view : b.store = m.asSource.store) (carry : k.Carries b q)
    {p : Place} {v : Held} (get : m.store.get? p = some v) :
    q.store.get? (p.renamed (viewNames m.running)) = some (v.renamed (viewNames m.running)) := by
  have named : b.store.get? (p.renamed (viewNames m.running)) = some (v.renamed (viewNames m.running)) := by
    rw [view]
    exact (Store.get?_renamed (viewNames_injective _) m.store p).trans (by rw [get]; rfl)
  have kept := KeptSteps.get_store k named
  change (k.add b).store.get? _ = _ at kept
  unfold Store.get? at kept ⊢
  rw [carry.store] at kept
  exact kept

theorem headerCounts (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (counts : ∀ p v, q.store.get? p = some v → v.counted) :
    ∀ p v, m.store.get? p = some v → v.counted := by
  intro p v get
  have bound := counts _ _ (headerGet view carry get)
  cases v with
  | owned _ | ref _ _ => trivial
  | range base es ks =>
    simpa only [Held.renamed, Held.counted, List.length_map] using bound

/-- Use the actual lookup to identify the prepared value before looking
up its declaration in the projected activation. This covers a range
with no elements, whose base still determines the key flag. -/
theorem headerSelection {T : Type} {body : Body T} {runs : String → Option Bool}
    {act : ActId} {r : StrandReach} {home : String → ActId} {names : List String}
    {value : String → Held}
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (prepared : PreparedReads r m.store home names value)
    (mapped : ∀ x ∈ names, (holderRead r home x).place.renamed (viewNames m.running) =
      Place.binding act x)
    (held : ReferenceKinds.HeldSo body runs q.store act)
    (decl : ∀ x ∈ names, ∃ ty, body.decl? x = some (ty, .ref)) :
    ∀ x ∈ names, ∀ v, m.store.get? (holderRead r home x).place = some v →
      ∃ z, v.sel? = some z ∧ z.run? = runs x := by
  intro x mem v get
  have ref := prepared.reference x mem
  rw [Option.some.inj ((prepared.lookup x mem).symm.trans get)] at ref
  obtain ⟨ty, named⟩ := decl x mem
  have found := headerGet view carry get
  rw [mapped x mem] at found
  cases v with
  | owned _ => cases ref
  | ref p ks =>
    exact ⟨.one p, rfl, held x ty named _ (.one (p.renamed (viewNames m.running))) found rfl⟩
  | range base es ks =>
    let g := viewNames m.running
    exact ⟨.elems base es, rfl, held x ty named _
      (.elems ⟨base.toPlace.renamed g, base.start⟩ (es.map (·.renamed g))) found rfl⟩

theorem projectedHeaderAnswers {T K : Type} [DecidableEq T] {tc : TypeCells T}
    {r : StrandReach} {home : String → ActId} {base : ActId} {x : SourceTypes T} {code : SiteCode}
    {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}
    {nodes : SourcePt → Option (Nat × Nat)} {fns : Prog T K} {site : SourcePt → Option (String × Nat)}
    {pt : SourcePt} {act : ActId} {fn j : Nat} {c : Ctx T} {a : AState T} {node : Node T}
    {f : SourceFn} {kw : KeyWidths} {widths : List Nat}
    {lower upper : Place} {next : Int → Int → List (String × Held) → SourcePt} {leave : SourcePt}
    (typed : SourceTyped x code tc pr bodies nodes fns site)
    (point : nodes pt = some (fn, j)) (found : nodeAt? tc bodies pr fn j = some (c, a, node))
    (header : (codePlan x tc code pt act).header = some (f, { pt with caller := none }))
    (expanded : expandBlocks (nodeTape sourceWidths c (x.runs fn) a node) widths =
      some (nodeTape kw c (x.runs fn) a node))
    (row : code.rowAt pt act = headerReads lower upper home (usedRefs f [pt.pos]) next leave)
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (counts : ∀ p v, q.store.get? p = some v → v.counted)
    (ends : RowAnswers tc r (code.rowAt pt act) (nodeTape kw c (x.runs fn) a node) m.store)
    (copies : ∀ lo hi : Int,
      m.store.get? (lower.redirectBy r.redirect) = some (.owned (.int 64 false lo)) →
      m.store.get? (upper.redirectBy r.redirect) = some (.owned (.int 64 false hi)) →
      lo < hi → (∃ value, PreparedReads r m.store home (usedRefs f [pt.pos]) value) ∧
        (∀ y ∈ usedRefs f [pt.pos], (holderRead r home y).place.renamed (viewNames m.running) =
          Place.binding base y) ∧ ReferenceKinds.HeldSo c.body (x.runs fn) q.store base) :
    RowAnswers tc r (code.rowAt pt act)
      (nodeTape kw c (x.runs fn) a (node.preparing (usedRefs f [pt.pos]))) m.store := by
  refine headerNodeAnswers typed point found header expanded row (headerCounts view carry counts) ends ?_
  intro lo hi low high lt
  obtain ⟨⟨value, prep⟩, mapped, held⟩ := copies lo hi low high lt
  have checked := typed.rows pt act fn j c a node point found
  exact headerSelection view carry prep mapped held (headerKinds checked header).2

#print axioms projectedHeaderAnswers
#print axioms headerGet
#print axioms headerCounts
#print axioms headerSelection

end Kernel.MemberEntry
