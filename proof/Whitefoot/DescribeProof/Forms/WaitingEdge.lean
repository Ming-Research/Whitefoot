module

public import Whitefoot.DescribeProof.Forms.WaitingOrigin
public import Whitefoot.DescribeProof.Forms.Entering

/-!
# The acts of an atomic statement's opening edge (part L8, #2123)

Use the destination recovered from the actual begin. The edge reads every
handle, then opens the state of each object the statement names, one after
another (`ObjectOpening`), and the guard's acts follow. The edge also records which
versions name the states it opens.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

variable {σ : StateSetting}

/-- The three acts between the handle read and the guard. -/
def openingActs (tag : String → String) (x binder : String) (sty rty : σ.Ty) : List (Act σ) :=
  [.atomic (referentName binder) (tag "state") sty (tag "atomic"),
   .form (tag "reference") (referentName binder) [] rty none,
   .declare x binder (tag "reference") (tag "binding")]

/-- What the acts that open the block name for one object of the statement. -/
structure ObjectOpening (σ : StateSetting) where
  tag : String → String
  x : String
  binder : String
  sty : σ.Ty
  rty : σ.Ty

def ObjectOpening.acts (op : ObjectOpening σ) : List (Act σ) := openingActs op.tag op.x op.binder op.sty op.rty

private theorem binds_openings {sp : SourceStateParams σ} {rd : ActReads σ} {tag : Nat → String → String}
    {b : String → String} (ts : List (String × Tree)) (n : Nat) {binds : List (Act σ)}
    (made : stateBinds sp rd tag (((ts.map (·.2)).zip (ts.map fun t => (t.1, b t.1))).zipIdx n) = some binds) :
    ∃ ops : List (ObjectOpening σ), binds = ops.flatMap ObjectOpening.acts ∧ ops.map (·.binder) = ts.map fun t => b t.1 := by
  induction ts generalizing n binds with
  | nil =>
    have made : some [] = some binds := made
    cases made
    exact ⟨[], rfl, rfl⟩
  | cons t ts ih =>
    have made : stateBinds sp rd tag (((t.2, t.1, b t.1), n) ::
        ((ts.map (·.2)).zip (ts.map fun t => (t.1, b t.1))).zipIdx (n + 1)) = some binds := made
    rw [stateBinds] at made
    obtain ⟨ht, typed, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨sty, state, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨rty, ref, made⟩ := Option.bind_eq_some_iff.1 made
    dsimp only at made
    obtain ⟨more, rest, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨ops, rfl, names⟩ := ih (n + 1) rest
    cases made
    exact ⟨{ tag := tag n, x := t.1, binder := b t.1, sty, rty } :: ops, rfl, congrArg (b t.1 :: ·) names⟩

theorem openings_plain : ∀ ops : List (ObjectOpening σ), Plain (ops.flatMap ObjectOpening.acts)
  | [] => plain_nil
  | _ :: ops => plain_append (plain_cons rfl (plain_cons rfl (plain_cons rfl plain_nil))) (openings_plain ops)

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
    {entry : Arrival} (entered : enterWith fn.body f.point.pos 0 = some entry) :
    let rd := actReads (R.params src) (R.stateParams src) (R.source src) fn f.point
    let fuel := tree.stmt.tokens.length * 4 + 8
    ∃ (tag : Nat → String → String) (walks : List (Act (R.setting src))) (ops : List (ObjectOpening (R.setting src)))
        (gs : List (Act (R.setting src))) (owns : List (String × String)),
      atomicTargets tree.stmt ≠ [] ∧
      handleReads (guardReadsAt (R.stateParams src) fn f.point.pos tree.stmt rd).names rd fuel tag
        ((atomicTargets tree.stmt).map (·.2)).zipIdx = some walks ∧
      ops.map (·.binder) = ((atomicTargets tree.stmt).map fun t => binderName t.1 (f.point.pos ++ [0])) ∧
      (∃ name site, guardActs (R.params src) (R.stateParams src) (R.source src) fn f.point tree.stmt rd fuel
        name site = some gs) ∧
      OnEdge R src f st (walks ++ ops.flatMap ObjectOpening.acts ++ gs) ∧
      symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
        mkEdge fn f.point [] 0 (some entry) (walks ++ ops.flatMap ObjectOpening.acts ++ gs) none owns := by
  intro rd fuel
  obtain ⟨some_, listed, _⟩ := H.listed accepts reads
  generalize eq : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point = edges at some_ listed ⊢
  have stage : listStage? (R.params src) (R.source src) fn.name tree.stmt f.point.phase = none := by
    simp [listStage_eq, kind]
  have test : testKind? tree.stmt = none := by simp [testKind?, valueForm?, kind]
  simp only [symEdgesOf, H.stands, stage, statementMove_none (Opening.whole_atomic kind)] at eq
  simp only [stmtEdges, first, early0, test, kind, Option.getD_none, ↓reduceIte] at eq
  split at eq
  · rename_i b bs handles binds gs dest bound read made guarded into
    have same := Option.some.inj (into.symm.trans entered)
    subst dest
    have nonempty : atomicTargets tree.stmt ≠ [] := by
      intro no
      rw [atomicBindings, no] at bound
      cases bound
    obtain ⟨ops, rfl, names⟩ := binds_openings (b := fun x => binderName x (f.point.pos ++ [0]))
      (atomicTargets tree.stmt) 0 made
    have plain := (RootTypes.reads_rootless _ read).plain
    let tag := fun (t : String) => s!"{f.point.pos}.{(0 : Nat)} {t}"
    have guard_ : guardActs (R.params src) (R.stateParams src) (R.source src) fn f.point tree.stmt rd fuel
        (tag "guard") (tag "guard holds") = some gs := guarded
    refine ⟨_, handles, ops, gs, _, nonempty, read, names, ⟨_, _, guard_⟩, ?_, eq.symm⟩
    rw [← eq] at listed some_
    exact onEdge_of_made listed some_ (plain_append (plain_append plain (openings_plain ops)) (guard_plain guard_))
  · exact absurd eq.symm some_

end Kernel.FormsProof
