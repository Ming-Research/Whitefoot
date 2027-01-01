module

public import Whitefoot.ReadProgram.Issue
public import Whitefoot.DescribeProof.RootTypes.Arrive

/-! # A branch-local delivery identifies its own call [GIVE-1, OP-10] -/

@[expose] public section

namespace Kernel.SiteCode
open DescribeProof

/-- A walk from another statement can reach phase one only at an
empty loop. In particular it cannot arrive at a delivery's phase one. -/
private theorem localPosition {c : SiteCode} {fn : SourceFn} {pos atPos : SPos}
    {s : Tree} {n i : Nat} {name : String}
    (notLoop : Formed.prodAt fn.body atPos ≠ some "loop_stmt")
    (resume : c.suppliedResume fn pos s n i = some { fn := name, pos := atPos, phase := 1 }) :
    pos = atPos := by
  unfold suppliedResume at resume
  dsimp only at resume
  split at resume
  · have ph : afterListed n i = 1 := congrArg SourcePt.phase (Option.some.inj resume)
    unfold afterListed at ph
    split at ph <;> omega
  split at resume
  · cases resume
  split at resume
  · obtain ⟨a, step, done⟩ := Option.bind_eq_some_iff.mp resume
    unfold stmtContinuation at done
    split at done
    · rcases a with ⟨⟨q, ph⟩, passed⟩
      have eq : q = atPos := congrArg SourcePt.pos (Option.some.inj done)
      have one : ph = 1 := congrArg SourcePt.phase (Option.some.inj done)
      subst q
      exact False.elim (notLoop ((RootTypes.resume_between _ _ _ _ _ _ step).2 one))
    · exact congrArg SourcePt.pos (Option.some.inj done)
  · exact congrArg SourcePt.pos (Option.some.inj resume)

private def writtenOffset (e : Tree) : Option Nat := do
  let [.node "call" ks] := e.kids | none
  let callee ← ks.find? (·.prod == "callee")
  let tok ← callee.tokens.head?
  return tok.start

private theorem localCandidate {c : SiteCode} {fn : SourceFn} {raw : Tree}
    {name : String} {pos : SPos} {offset : Nat}
    (lookup : c.base.source.fn? name = some fn)
    (placed : stmtAt fn.body pos = some raw)
    (notLoop : raw.stmt.prod ≠ "loop_stmt")
    (found : offset ∈ c.returnTokens { fn := name, pos, phase := 1 }) :
    ∃ e ∈ rowExprs raw.stmt, writtenOffset e = some offset := by
  unfold returnTokens at found
  simp only [lookup] at found
  obtain ⟨q, _, items⟩ := List.mem_flatMap.mp found
  obtain ⟨tree, atQ, items⟩ := List.mem_flatMap.mp items
  obtain ⟨⟨e, i⟩, expr, hit⟩ := List.mem_filterMap.mp items
  dsimp only at hit
  split at hit
  · rename_i ks kids
    obtain ⟨callee, called, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨tok, head, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨target, _, hit⟩ := Option.bind_eq_some_iff.mp hit
    split at hit
    · obtain ⟨next, resumed, hit⟩ := Option.bind_eq_some_iff.mp hit
      change (guard (next = ({ fn := name, pos, phase := 1 } : SourcePt)) >>= fun _ =>
        some tok.start) = some offset at hit
      by_cases eq : next = ({ fn := name, pos, phase := 1 } : SourcePt)
      · subst next
        have localPos : q = pos := localPosition (by simp [Formed.prodAt, placed, notLoop]) resumed
        subst q
        have same : tree = raw := Option.some.inj ((Option.mem_toList.mp atQ).symm.trans placed)
        subst tree
        have token : tok.start = offset := by simpa [guard] using hit
        exact ⟨e, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp expr),
          by simp [writtenOffset, kids, called, head, token]⟩
      · simp [guard, eq, show (failure : Option Unit) = none from rfl] at hit
    · cases hit
  · cases hit

theorem giveUnique {c : SiteCode} {fn : SourceFn} {raw : Tree} {name : String}
    {pos : SPos} {a b : Nat} (lookup : c.base.source.fn? name = some fn)
    (placed : stmtAt fn.body pos = some raw) (give : raw.stmt.prod = "give_stmt")
    (left : a ∈ c.returnTokens { fn := name, pos, phase := 1 })
    (right : b ∈ c.returnTokens { fn := name, pos, phase := 1 }) :
    a = b := by
  have other : raw.stmt.prod ≠ "loop_stmt" := by simp [give]
  obtain ⟨e, he, first⟩ := localCandidate lookup placed other left
  obtain ⟨t, ht, second⟩ := localCandidate lookup placed other right
  simp only [rowExprs, give, Option.mem_toList] at he ht
  cases Option.some.inj (he.symm.trans ht)
  exact Option.some.inj (first.symm.trans second)

#print axioms giveUnique

end Kernel.SiteCode

namespace Kernel.Reader
open Prelude

/-- A delivery's original callee determines the window entry on the
prepared code, including when both branches select the same instance. -/
theorem giveWindow {R : Reader} {src : SourceProgram} {inputs : Inputs} {c : LinkedSites}
    {r : ReadProgram.Parallel} {formal : String → Nat → Option String}
    {fn : SourceFn} {raw : Tree} {name : String} {pos : SPos}
    {token i : Nat} {d : Definition SourcePt}
    (prepared : R.codeFor src inputs = some c)
    (library : R.library src = r.library formal) (selected : c.definitions[i]? = some d)
    (lookup : r.code.base.source.fn? name = some fn)
    (placed : stmtAt fn.body pos = some raw) (give : raw.stmt.prod = "give_stmt")
    (found : token ∈ r.code.returnTokens { fn := name, pos, phase := 1 }) :
    Code.windowEntry c (suppliedPt i) { fn := name, pos, phase := 1 } =
      d.windowEntry (!(formal name token).isSome) := by
  refine codeFor_window_token prepared library selected found ?_
  intro k candidate
  rw [SiteCode.giveUnique lookup placed give candidate found]

#print axioms giveWindow

end Kernel.Reader
