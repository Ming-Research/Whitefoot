module

public import Whitefoot.SourceSites

/-! # The call syntax at a saved window continuation [OP-10]

The target identifies an instance. A formal call and a direct call can
select the same instance. Resolve the written token at the caller's saved
point, retaining the result-list index and the member's region. -/

@[expose] public section

namespace Kernel.SiteCode

/-- A supplied expression statement releases its result at phase 15.
A plain binding or an in-place update has already installed the result
at its successor. Other calls resume in their own statement. -/
def suppliedResume (c : SiteCode) (f : SourceFn) (pos : SPos) (s : Tree)
    (count index : Nat) : Option SourcePt := do
  let here : SourcePt := { fn := f.name, pos }
  if s.prod == "return_stmt" && count > 1 then
    return { here with phase := afterListed count index }
  if s.prod == "expr_stmt" then return { here with phase := 15 }
  if (s.prod == "let_stmt" && s.kids.any (·.prod == "ordinary_let_rhs")) ||
      (s.prod == "set_stmt" && (targetUpdateOf? c.base.params c.base.source f.name s).isSome) then
    let target ← followingWith f.body pos
    let ((p, ph), _) := stmtContinuation posInfo f pos target
    return { fn := f.name, pos := p, phase := ph }
  return { here with phase := 1 }

/-- Window operations have no waiting form. The token is that of the
callee, which keeps its offset when part moves replace arguments. -/
def returnTokens (c : SiteCode) (saved : SourcePt) : List Nat :=
  match c.base.source.fn? saved.fn with
  | none => []
  | some f => (bodyPositions f.body).flatMap fun pos =>
    let statements := (stmtAt f.body pos).toList
    statements.flatMap fun raw =>
      let s := raw.stmt
      let es := rowExprs s
      es.zipIdx.filterMap fun (e, i) => do
        let [.node "call" ks] := e.kids | none
        let callee ← ks.find? (·.prod == "callee")
        let token ← callee.tokens.head?
        let someTarget ← c.base.params.target f.name token.start
        let .supplied _ := someTarget.kind | none
        let q ← c.suppliedResume f pos s es.length i
        let resume := match saved.inside with
          | none => q
          | some w => w.next q
        guard (resume = saved)
        return token.start

def indirectAt (c : SiteCode) (formal : String → Nat → Option String) (saved : SourcePt) : Bool :=
  (c.returnTokens saved).any fun offset => (formal saved.fn offset).isSome

theorem indirectAt_token {c : SiteCode} {formal : String → Nat → Option String}
    {saved : SourcePt} {token : Nat} (found : token ∈ c.returnTokens saved)
    (agree : ∀ k ∈ c.returnTokens saved, (formal saved.fn k).isSome = (formal saved.fn token).isSome) :
    c.indirectAt formal saved = (formal saved.fn token).isSome := by
  unfold indirectAt
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  exact ⟨fun ⟨k, hk, h⟩ => (agree k hk).symm.trans h, fun h => ⟨token, found, h⟩⟩

end Kernel.SiteCode
