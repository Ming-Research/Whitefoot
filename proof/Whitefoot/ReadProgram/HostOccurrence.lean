module

public import Whitefoot.ReadProgram.Agreement
public import Whitefoot.SafetyProof.HostPosts

@[expose] public section

namespace Kernel.ReadProgram

/-- The reading of the call the row at the point makes. Every argument is
looked up through that one occurrence, also beside another host call of the
same statement. -/
theorem Parallel.hostRootsAt {r : Parallel} {pt : SourcePt} {f : SourceFn} {e : Tree}
    {scope : List (String × String)} {fuel : Nat} {as : List Tree}
    {t : CallTarget} {fn names ends sig ty written}
    (source : r.code.base.source.fn? pt.fn = some f)
    (row : MemberEntry.expressionAt r.code.base.params r.code.base.source f pt = some (e, scope, fuel))
    (target : instanceOf? r.code.base.params r.code.base.source pt.fn none e = some (t, as))
    (kind : t.kind = .host fn names ends)
    (decl : declarationOf? r.built r.outer r.input.chapterSetting some fn = some (sig,ty,written))
    (act : ActId) (store : Store) :
    r.hostRoots pt act store =
      MemberEntry.readHostEntries sig t r.code.base.params r.code.base.source pt act scope fuel store as := by
  simp [Parallel.hostRoots, source, row, target, kind, decl]

end Kernel.ReadProgram

#print axioms Kernel.ReadProgram.Parallel.hostRootsAt

namespace Kernel.ReadProgram
open MemberEntry
attribute [local irreducible] project

/-- Specialize the two host conclusions to the accepted reader. The
selected call gives the lookup offset. Acceptance supplies declaration
agreement and the restriction on the positions of range writes. -/
theorem acceptedHostAt {g : Given} {std : Modules.DirId} {p : SourceProgram}
    {pt : SourcePt} {f : SourceFn} {e : Tree} {scope : List (String × String)} {fuel : Nat} {as : List Tree}
    {t : CallTarget} {fn names} {sig ty written}
    {mk : SourcePt → List Passed → SourcePt} {hs : List Held} {dst : Place}
    {resume : SourcePt} {reach : StrandReach} {store after : Store}
    {before events : List RowEvent} {args waits dest writes next params targets} {act : ActId}
    (ok : (reader g std).Accepts p)
    (source : ((reader g std).source p).fn? pt.fn = some f)
    (row : expressionAt ((reader g std).params p) ((reader g std).source p) f pt = some (e, scope, fuel))
    (target : instanceOf? ((reader g std).params p) ((reader g std).source p) pt.fn none e = some (t, as))
    (kind : t.kind = .host fn names false)
    (decl : (reader g std).declaration p fn = some (sig,ty,written))
    (run : execRow reach (enterTarget mk t hs dst (some resume)) store before =
      .ok after events (.host fn args waits dest writes next))
    (passed : HostPassed ((reader g std).setting p) sig args writes params targets)
    (read : ∀ x ∈ names, ∀ (k : Nat) u, sig.params[k]? = some (x,u,true) →
      ∃ mode atom v, t.params[k]? = some (x,mode) ∧ as[k]? = some atom ∧
        hs[k]? = some v ∧ readHostAtom ((reader g std).params p) ((reader g std).source p)
          pt act scope fuel after (x,mode) atom = some v)
    (kept : String → Prop)
    (recover : ∀ x, kept x → ∃ k : Nat, ∃ u atom w,
      sig.params[k]? = some (x,u,false) ∧ t.params[k]? = some (x,.owned) ∧
      as[k]? = some atom ∧ hs[k]? = some (.owned w) ∧
      readHostAtom ((reader g std).params p) ((reader g std).source p) pt act
        scope fuel after (x,.owned) atom = some (.owned w))
    (bounds : ∀ e ∈ sig.contract.ensures, ∃ op a b,
      (e.atResult sig.contract.result).1 = .rel (.cmp op a b) ∧
      BoundFrom sig.contract.result kept a ∧ BoundFrom sig.contract.result kept b) :
    let R := reader g std
    let entries := R.hostArguments p pt act after
    HostPostsAgree (R.setting p) sig ty entries params (.binding act sig.contract.result) after ∧
      hostTargets? (R.setting p) entries (((R.setting p).rowWrites sig.fn).map Prod.fst) = some targets := by
  have roots : (reader g std).hostArguments p pt act after =
      readHostEntries sig t ((reader g std).params p) ((reader g std).source p) pt act
        scope fuel after as :=
    Parallel.hostRootsAt (r := project g p) (pt := pt) source row
      target kind decl act after
  obtain ⟨offset, found⟩ := instanceOf?_target target
  obtain ⟨other, result, ws, d, lookup, _, agrees⟩ := declarations_agree ok pt.fn offset t found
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
