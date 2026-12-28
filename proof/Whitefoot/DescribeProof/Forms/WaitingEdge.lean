import Whitefoot.DescribeProof.Forms.AtomicStops
import Whitefoot.DescribeProof.Forms.WaitingOrigin

/-!
# The acts of an atomic statement's opening edge (part L8, #2123)

Use the target and destination recovered from the actual begin. The
single state binding follows the handle read and precedes every guard act.
The edge also records which version names the state it opens.
-/

namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

variable {σ : StateSetting}

/-- The three acts between the handle read and the guard. -/
def openingActs (tag : String → String) (x binder : String) (sty rty : σ.Ty) : List (Act σ) :=
  [.atomic (referentName binder) (tag "state") sty (tag "atomic"),
   .form (tag "reference") (referentName binder) [] rty none,
   .declare x binder (tag "reference") (tag "binding")]

private theorem one_binding {sp : SourceStateParams σ} {rd : ActReads σ} {tag : Nat → String → String}
    {p : Tree} {x binder : String} {binds : List (Act σ)}
    (made : stateBinds sp rd tag [((p, x, binder), 0)] = some binds) :
    ∃ ht sty rty, rd.exprTy (.node "expr" [.node "atom" [p]]) = some ht ∧
      sp.stateOf ht = some sty ∧ sp.refOf sty = some rty ∧ binds = openingActs (tag 0) x binder sty rty := by
  rw [stateBinds] at made
  obtain ⟨ht, typed, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨sty, state, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨rty, ref, made⟩ := Option.bind_eq_some_iff.1 made
  dsimp only at made
  obtain ⟨more, rest, made⟩ := Option.bind_eq_some_iff.1 made
  rw [stateBinds] at rest
  cases rest
  cases made
  exact ⟨ht, sty, rty, typed, state, ref, rfl⟩

private theorem guard_plain {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {fn : SourceFn} {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat}
    {name site : String} {gs : List (Act σ)}
    (made : guardActs prm sp source fn pt tree rd fuel name site = some gs) : Plain gs := by
  unfold guardActs at made
  split at made
  · obtain ⟨⟨acts, x⟩, found, eq⟩ := Option.map_eq_some_iff.1 made
    cases eq
    exact plain_append (expr_rootless found).plain (plain_cons rfl plain_nil)
  · cases made
    exact plain_nil

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree}
  {st : State (R.setting src)} {inputs : SValuation → Prop}

/-- Recover the exact symbolic edge as well as the prefix that the
transfer retains, even when the block starts with invariant statements. -/
theorem waiting_edge (H : Here R src m prior s f strand fn tree st inputs)
    (accepts : R.Accepts src) (reads : R.Reads src)
    (first : f.point.phase = 0) (kind : tree.stmt.prod = "atomic_stmt")
    {x : String} {p : Tree} (single : atomicTargets tree.stmt = [(x, p)])
    {entry : Arrival} (entered : enterWith fn.body f.point.pos 0 = some entry) :
    let rd := actReads (R.params src) (R.stateParams src) (R.source src) fn f.point
    let fuel := tree.stmt.tokens.length * 4 + 8
    let binder := binderName x (f.point.pos ++ [0])
    ∃ tag : String → String, ∃ walk q root ht sty rty gs,
      placeActs rd (tag "handle") fuel p = some (walk, q) ∧ q.root = some root ∧ q.through = none ∧
      rd.exprTy (.node "expr" [.node "atom" [p]]) = some ht ∧
      (R.stateParams src).stateOf ht = some sty ∧ (R.stateParams src).refOf sty = some rty ∧
      guardActs (R.params src) (R.stateParams src) (R.source src) fn f.point tree.stmt rd fuel
        (tag "guard") (tag "guard holds") = some gs ∧
      let acts := (walk ++ [.read (tag "handle") root q.path]) ++ openingActs tag x binder sty rty ++ gs
      OnEdge R src f st acts ∧
      symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
        mkEdge fn f.point [] 0 (some entry) acts none [(tag "state", referentName binder)] := by
  intro rd fuel binder
  obtain ⟨some_, listed, _⟩ := H.listed accepts reads
  generalize eq : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point = edges at some_ listed ⊢
  have stage : listStage? (R.params src) (R.source src) fn.name tree.stmt f.point.phase = none := by
    simp [listStage?, kind]
  have test : testKind? tree.stmt = none := by simp [testKind?, valueForm?, kind]
  simp only [symEdgesOf, H.stands, stage, Opening.whole_atomic kind] at eq
  simp only [stmtEdges, first, early0, test, kind, Option.getD_none, ↓reduceIte] at eq
  split at eq
  · rename_i b bs handles binds gs dest bound read made guarded into
    have same := Option.some.inj (into.symm.trans entered)
    subst dest
    rw [atomicBindings, single] at bound made
    rw [single] at read
    change [(x, binder)] = b :: bs at bound
    cases bound
    obtain ⟨ht, sty, rty, typed, state, ref, rfl⟩ := one_binding (p := p) (x := x) (binder := binder) made
    have plain := (RootTypes.reads_rootless _ read).plain
    let tag := fun (t : String) => s!"{f.point.pos}.{(0 : Nat)} {t}"
    have guard_ : guardActs (R.params src) (R.stateParams src) (R.source src) fn f.point tree.stmt rd fuel
        (tag "guard") (tag "guard holds") = some gs := guarded
    rw [List.map_cons, List.map_nil, List.zipIdx_cons, handleReads] at read
    obtain ⟨⟨walk, q⟩, gives, read⟩ := Option.bind_eq_some_iff.1 read
    dsimp only at read
    split at read
    · rename_i root root_ direct
      obtain ⟨tail, rest, out⟩ := Option.bind_eq_some_iff.1 read
      have nil : some ([] : List (Act (R.setting src))) = some tail := rest
      cases nil
      obtain rfl := Option.some.inj out
      refine ⟨tag, walk, q, root, ht, sty, rty, gs, gives, root_, direct, typed, state, ref, guard_, ?_, eq.symm⟩
      rw [← eq] at listed some_
      exact onEdge_of_made listed some_ (plain_append (plain_append plain
        (plain_cons rfl (plain_cons rfl (plain_cons rfl plain_nil)))) (guard_plain guard_))
    · cases read
  · exact absurd eq.symm some_

end Kernel.FormsProof
