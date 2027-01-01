module

public import Whitefoot.ReadProgram.Agreement
public import Whitefoot.SafetyProof.HostPosts

@[expose] public section

namespace Kernel.ReadProgram

private theorem firstSome {α β : Type} {g : α → Option β} {a : α} {b : β}
    {pre post : List α} (skip : ∀ x ∈ pre, g x = none) (hit : g a = some b) :
    (pre ++ a :: post).findSome? g = some b := by
  induction pre with
  | nil => simp only [List.nil_append, List.findSome?_cons, hit]
  | cons x xs ih =>
    rw [List.cons_append, List.findSome?_cons, skip x List.mem_cons_self]
    exact ih fun y hy => skip y (List.mem_cons_of_mem _ hy)

/-- The caller, offset, declaration and scope are those of one
occurrence. An earlier non-host call cannot change its reading. -/
theorem Parallel.hostRootsAt {r : Parallel} {pt : SourcePt} {f : SourceFn} {s call : Tree}
    {pre post : List Tree} {t : CallTarget} {fn names ends sig ty written}
    (source : r.code.base.source.fn? pt.fn = some f)
    (stmt : stmtAt f.body pt.pos = some s) (position : s.stmt.own = pre ++ call :: post)
    (prior : ∀ x ∈ pre, x.prod = "call" → ∀ u, instanceAt r.code.base.params pt.fn x = some u →
      ∀ n ws last, u.kind ≠ .host n ws last)
    (form : call.prod = "call") (target : instanceAt r.code.base.params pt.fn call = some t)
    (kind : t.kind = .host fn names ends)
    (decl : declarationOf? r.built r.outer r.input.chapterSetting some fn = some (sig,ty,written))
    (act : ActId) (store : Store) :
    r.hostRoots pt act store =
      MemberEntry.readHostEntries sig t r.code.base.params r.code.base.source pt act
        (scopeAt f pt.pos) (s.tokens.length * 4 + 8) store (callArgs call.kids) := by
  have skip : ∀ x ∈ pre, r.hostEntriesAt pt act store f s x = none := by
    intro x mem
    unfold Parallel.hostEntriesAt
    by_cases h : x.prod = "call"
    · cases ht : instanceAt r.code.base.params pt.fn x with
      | none => simp [h]
      | some u =>
        cases hk : u.kind with
        | supplied => simp [h, hk]
        | host => exact (prior x mem h u ht _ _ _ hk).elim
    · simp [h, guard]
  have hit : r.hostEntriesAt pt act store f s call =
      some (MemberEntry.readHostEntries sig t r.code.base.params r.code.base.source pt act
        (scopeAt f pt.pos) (s.tokens.length * 4 + 8) store (callArgs call.kids)) := by
    simp [Parallel.hostEntriesAt, form, target, kind, decl, guard]
  unfold Parallel.hostRoots
  rw [source]
  simp only [stmt, position, firstSome skip hit, Option.getD_some]
  <;> rfl

end Kernel.ReadProgram

#print axioms Kernel.ReadProgram.Parallel.hostRootsAt

namespace Kernel.ReadProgram
open MemberEntry
attribute [local irreducible] project

/-- Specialize the two host conclusions to the accepted reader. The
selected call gives the lookup offset. Acceptance supplies declaration
agreement and the restriction on the positions of range writes. -/
theorem acceptedHostAt {g : Given} {std : Modules.DirId} {p : SourceProgram}
    {pt : SourcePt} {f : SourceFn} {s call : Tree} {pre post : List Tree}
    {t : CallTarget} {fn names} {sig ty written}
    {mk : SourcePt → List Passed → SourcePt} {hs : List Held} {dst : Place}
    {resume : SourcePt} {reach : StrandReach} {store after : Store}
    {before events : List RowEvent} {args waits dest writes next params targets} {act : ActId}
    (ok : (reader g std).Accepts p)
    (source : ((reader g std).source p).fn? pt.fn = some f)
    (stmt : stmtAt f.body pt.pos = some s) (position : s.stmt.own = pre ++ call :: post)
    (prior : ∀ x ∈ pre, x.prod = "call" → ∀ u, instanceAt ((reader g std).params p) pt.fn x = some u →
      ∀ n ws last, u.kind ≠ .host n ws last)
    (form : call.prod = "call") (target : instanceAt ((reader g std).params p) pt.fn call = some t)
    (kind : t.kind = .host fn names false)
    (decl : (reader g std).declaration p fn = some (sig,ty,written))
    (run : execRow reach (enterTarget mk t hs dst (some resume)) store before =
      .ok after events (.host fn args waits dest writes next))
    (passed : HostPassed ((reader g std).setting p) sig args writes params targets)
    (read : ∀ x ∈ names, ∀ (k : Nat) u, sig.params[k]? = some (x,u,true) →
      ∃ mode label atom v, t.params[k]? = some (x,mode) ∧ (callArgs call.kids)[k]? = some (label,atom) ∧
        hs[k]? = some v ∧ readHostAtom ((reader g std).params p) ((reader g std).source p)
          pt act (scopeAt f pt.pos) (s.tokens.length * 4 + 8) after (x,mode) atom = some v)
    (kept : String → Prop)
    (recover : ∀ x, kept x → ∃ k : Nat, ∃ u label atom w,
      sig.params[k]? = some (x,u,false) ∧ t.params[k]? = some (x,.owned) ∧
      (callArgs call.kids)[k]? = some (label,atom) ∧ hs[k]? = some (.owned w) ∧
      readHostAtom ((reader g std).params p) ((reader g std).source p) pt act
        (scopeAt f pt.pos) (s.tokens.length * 4 + 8) after (x,.owned) atom = some (.owned w))
    (bounds : ∀ e ∈ sig.contract.ensures, ∃ op a b,
      (e.atResult sig.contract.result).1 = .rel (.cmp op a b) ∧
      BoundFrom sig.contract.result kept a ∧ BoundFrom sig.contract.result kept b) :
    let R := reader g std
    let entries := R.hostArguments p pt act after
    HostPostsAgree (R.setting p) sig ty entries params (.binding act sig.contract.result) after ∧
      hostTargets? (R.setting p) entries (((R.setting p).rowWrites sig.fn).map Prod.fst) = some targets := by
  have roots : (reader g std).hostArguments p pt act after =
      readHostEntries sig t ((reader g std).params p) ((reader g std).source p) pt act
        (scopeAt f pt.pos) (s.tokens.length * 4 + 8) after (callArgs call.kids) :=
    Parallel.hostRootsAt (r := project g p) (pt := pt) source stmt position
      prior form target kind decl act after
  obtain ⟨token, _, found⟩ := Option.bind_eq_some_iff.mp target
  obtain ⟨other, result, ws, d, lookup, _, agrees⟩ := declarations_agree ok pt.fn token.start t found
  obtain ⟨key, _, order, _⟩ := agrees.host fn names false kind
  rw [key] at decl
  rw [decl] at lookup
  cases lookup
  rw [← agrees.name] at order
  have shape := host_ranges_last ok found decl kind
  rw [← order] at shape
  have pair := hostAtTarget agrees kind run passed read shape kept recover bounds
  rw [← roots, order] at pair
  exact pair

end Kernel.ReadProgram

#print axioms Kernel.ReadProgram.acceptedHostAt
