module

public import Whitefoot.SafetyProof.HeaderCopies
public import Whitefoot.OwnProofs.KeptSteps
public import Whitefoot.OwnProofs.NamedBindings
public import Whitefoot.OwnProofs.ReferenceTracking

/-! # Reading a counted header through the stores at one projection boundary -/

@[expose] public section

namespace Kernel.MemberEntry

variable {m b q : Machine SourcePt} {k : InOrder.Kept}

/-- Only the store of the boundary machine is used. The projection may
have inserted events and may still hold names of earlier iterations. -/
theorem headerGet {P : Type} {b q : Machine P} (view : b.store = m.asSource.store) (carry : k.Carries b q)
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
theorem headerSelected {T : Type} {body : Body T} {runs : String → Option Bool}
    {act : ActId} {p : Place} {x : String} {v : Held} {ty : T}
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (get : m.store.get? p = some v) (ref : v.targets.isSome = true)
    (mapped : p.renamed (viewNames m.running) = Place.binding act x)
    (held : ReferenceKinds.HeldSo body runs q.store act)
    (named : body.decl? x = some (ty, .ref)) :
    ∃ z, v.sel? = some z ∧ z.run? = runs x := by
  have found := headerGet view carry get
  rw [mapped] at found
  cases v with
  | owned _ => cases ref
  | ref p ks =>
    exact ⟨.one p, rfl, held x ty named _ (.one (p.renamed (viewNames m.running))) found rfl⟩
  | range base es ks =>
    let g := viewNames m.running
    exact ⟨.elems base es, rfl, held x ty named _
      (.elems ⟨base.toPlace.renamed g, base.start⟩ (es.map (·.renamed g))) found rfl⟩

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
  exact headerSelected view carry get ref (mapped x mem) held named

theorem headerBindingAllowed {s : Store} {r : StrandReach} {base : ActId} {x : String} {v : Held}
    (straight : r.redirect = []) (live : base ∈ s.acts)
    (get : s.get? (Place.binding base x) = some v) :
    (holderRead r (fun _ => base) x).defined s r.holding = true := by
  have reads := SavedReads.ofBindings (s := s) (home := fun _ => base)
    (names := [x]) (value := fun _ => v) straight (fun _ _ => live) (by
      intro y mem
      obtain rfl := List.mem_singleton.mp mem
      exact get)
  exact reads.allowed x List.mem_cons_self

private theorem wordBack {T : Type} {tc : TypeCells T} {v : Held} {g : Root → Root}
    (fit : Kind.admitsAt tc (some (.value tc.word)) (v.renamed g)) :
    Kind.admitsAt tc (some (.value tc.word)) v := by
  cases v <;> exact fit

/-- The projected row need only agree up to the second read. A stop at
either endpoint or during the later preparation requires no launch. -/
theorem headerEndpoints {T P : Type} {b q : Machine P} {tc : TypeCells T} {r u : StrandReach}
    {home : String → ActId} {base : ActId} {i top : String}
    {names : List String} {next : Int → Int → List (String × Held) → SourcePt}
    {leave : SourcePt} {rest : Held → Held → Row P}
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (mapped : ∀ x, (holderRead r home x).place.renamed (viewNames m.running) =
      Place.binding base x)
    (straight : u.redirect = []) (live : base ∈ q.store.acts)
    (answers : RowAnswers tc u
      (.read (Place.binding base i) fun v => .read (Place.binding base top) (rest v))
      [some (.value tc.word), some (.value tc.word)] q.store) :
    RowAnswers tc r (headerReads (Place.binding (home i) i) (Place.binding (home top) top)
      home names next leave) [some (.value tc.word), some (.value tc.word)] m.store := by
  have transport (x : String) (v : Held) (get : m.store.get? (holderRead r home x).place = some v) :
      q.store.get? (Place.binding base x) = some (v.renamed (viewNames m.running)) := by
    rw [← mapped x]
    exact headerGet view carry get
  simp only [headerReads, RowAnswers] at answers ⊢
  intro v _ low
  have first := transport i v low
  have allowed := headerBindingAllowed straight live first
  rw [holderRead, straight] at allowed
  rw [straight] at answers
  obtain ⟨kind, more⟩ := answers _ allowed first
  refine ⟨wordBack kind, ?_⟩
  intro w _ high
  have second := transport top w high
  have valid := headerBindingAllowed straight live second
  rw [holderRead, straight] at valid
  refine ⟨wordBack (more _ valid second).1, ?_⟩
  split
  · split
    · cases names <;> simp [readRefs, RowAnswers]
    · simp [RowAnswers]
  · simp [RowAnswers]

/-- One exchange of roots covers both endpoints and all the subsequent
copies, including names held outside the current member. -/
theorem memberHeaderPlaces {xs ys : List (ActId × MemberAt)} {act : ActId}
    {w : MemberAt} {r : StrandReach}
    (running : m.running = xs ++ (act, w) :: ys) (apart : ∀ y ∈ xs ++ ys, w.ApartFrom act y)
    (plain : r.redirect = []) (x : String) :
    (holderRead r (w.home act) x).place.renamed (viewNames m.running) = Place.binding w.base x := by
  rw [holderRead, plain]
  change Place.mk (viewNames m.running (.binding (w.home act x) x)) [] = _
  exact congrArg (fun root => Place.mk root []) (MemberSelections.memberRoots running apart x)

#print axioms memberHeaderPlaces
#print axioms headerEndpoints

theorem projectedHeaderAnswers {T K : Type} [DecidableEq T] {tc : TypeCells T}
    {r : StrandReach} {home : String → ActId} {base : ActId} {x : SourceTypes T} {code : SiteCode}
    {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}
    {nodes : SourcePt → Option (Nat × Nat)} {fns : Prog T K} {site : SourcePt → Option (String × Nat)}
    {pt : SourcePt} {act : ActId} {fn j : Nat} {c : Ctx T} {a : AState T} {node : Node T}
    {f : SourceFn} {kw : KeyWidths} {widths : List Nat}
    {i top : String} {u : StrandReach} {rest : Held → Held → Row SourcePt}
    {next : Int → Int → List (String × Held) → SourcePt} {leave : SourcePt}
    (typed : SourceTyped x code tc pr bodies nodes fns site)
    (point : nodes pt = some (fn, j)) (found : nodeAt? tc bodies pr fn j = some (c, a, node))
    (header : (codePlan x tc code pt act).header = some (f, { pt with caller := none }))
    (expanded : expandBlocks (nodeTape sourceWidths c (x.runs fn) a node) widths =
      some (nodeTape kw c (x.runs fn) a node))
    (row : code.rowAt pt act = headerReads (Place.binding (home i) i)
      (Place.binding (home top) top) home (usedRefs f [pt.pos]) next leave)
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (counts : ∀ p v, q.store.get? p = some v → v.counted)
    (mapped : ∀ y, (holderRead r home y).place.renamed (viewNames m.running) =
      Place.binding base y)
    (straight : u.redirect = []) (live : base ∈ q.store.acts)
    (answers : RowAnswers tc u
      (.read (Place.binding base i) fun v => .read (Place.binding base top) (rest v))
      (nodeTape kw c (x.runs fn) a node) q.store)
    (copies : ∀ lo hi : Int,
      m.store.get? (holderRead r home i).place = some (.owned (.int 64 false lo)) →
      m.store.get? (holderRead r home top).place = some (.owned (.int 64 false hi)) →
      lo < hi → (∃ value, PreparedReads r m.store home (usedRefs f [pt.pos]) value) ∧
        ReferenceKinds.HeldSo c.body (x.runs fn) q.store base) :
    RowAnswers tc r (code.rowAt pt act) (nodeTape kw c (x.runs fn) a node) m.store ∧
    RowAnswers tc r (code.rowAt pt act)
      (nodeTape kw c (x.runs fn) a (node.preparing (usedRefs f [pt.pos]))) m.store := by
  have checked := typed.rows pt act fn j c a node point found
  have words := (headerWords checked header expanded).2
  have ends : RowAnswers tc r (code.rowAt pt act) (nodeTape kw c (x.runs fn) a node) m.store := by
    rw [words] at answers
    rw [words, row]
    exact headerEndpoints view carry mapped straight live answers
  refine ⟨ends, ?_⟩
  refine headerNodeAnswers typed point found header expanded row (headerCounts view carry counts) ends ?_
  intro lo hi low high lt
  obtain ⟨⟨value, prep⟩, held⟩ := copies lo hi low high lt
  exact headerSelection view carry prep (fun y _ => mapped y) held (headerKinds checked header).2

#print axioms projectedHeaderAnswers
#print axioms headerGet
#print axioms headerCounts
#print axioms headerSelected
#print axioms headerSelection

end Kernel.MemberEntry
