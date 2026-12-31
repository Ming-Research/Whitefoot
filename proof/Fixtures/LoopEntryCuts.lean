import Whitefoot.DescribeProof.ReferentVersions.HeaderRuns
import Whitefoot.DescribeProof.ReferentVersions.HeaderChoices
import Whitefoot.DescribeProof.ReferentVersions.HeaderDeclarations
import Whitefoot.DescribeProof.ReferentVersions.HeaderInputs
import Whitefoot.DescribeProof.ReferentVersions.HeaderOrigins
import Whitefoot.DescribeProof.ReferentVersions.HeaderStatements
import Whitefoot.DescribeProof.ReferentVersions.DeclaredPaths
import Whitefoot.DescribeProof.ReferentVersions.ListedPaths
import Whitefoot.DescribeProof.ReferentVersions.Remaining
import Whitefoot.DescribeProof.ReferentVersions.LoopEntries

/-! # Applications at the entering and back edges of a loop (#2263) -/

namespace LoopEntryCuts

open Kernel Kernel.ReferentVersions

example : EveryRun fun R src s id fn _ known used history =>
    R.NoLengthReferences src → R.NoEntrySelections src →
    LoopEntryPassed R src s id fn known used history :=
  loopsPassTheirEntry_of

example : EveryRun fun R src s id fn row known used history =>
    BareHeaders R src fn row → HeadersUnderCuts R src s id fn row known used history :=
  headers_of_bare

#print axioms headers_of_bare
#print axioms HeaderOrigins.FinalRound.unique
-- Resolution changes the write list. Every saved choice still denotes
-- the same location when interpreted in the same state.
example {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {f : SourceFn} {sig : EntrySig σ} {hs result : List (SPt × HeaderInfo)}
    (entry : sp.entry f = some sig)
    (uses : (buildFn prm sp src f []).headers.any (·.2.readsStates) = true)
    (round : HeaderOrigins.FinalRound (buildFn prm sp src f []) (stepBound f) hs)
    (done : (buildFn prm sp src f []).settle (stepBound f) = some result)
    (st : State σ) (x : String) :
    FnCode.locations result st x = FnCode.locations hs st x :=
  HeaderOrigins.FinalRound.locations entry uses round done st x

-- A temporary input has a corresponding final transfer even if the
-- derivation drops a contradictory join arm in the final state.
example {R : Reader} {src : SourceProgram} {f : SourceFn} {p : SPt}
    {hs : List (SPt × HeaderInfo)} {st : State (R.setting src)}
    (accepts : R.Accepts src) (reads : R.Reads src) (hf : f ∈ (R.source src).fns)
    (atInput : ((buildFn (R.params src) (R.stateParams src) (R.source src) f []).statesWith hs).lookup p =
      some st) :
    ∃ actual, R.stateAt src p = some actual ∧ ∃ i,
      transfer (R.setting src) (fun _ _ => false)
        (fun q => ((buildFn (R.params src) (R.stateParams src) (R.source src) f []).statesWith hs).lookup q)
        i = some st ∧
      (i = SymCode.into (R.symbolic src) p ∨ ∃ e acts h h',
        i = .header e acts h ∧ SymCode.into (R.symbolic src) p = .header e acts h') :=
  HeaderOrigins.paired_input accepts reads hf atInput

#print axioms HeaderOrigins.paired_input
#print axioms HeaderOrigins.paired_induction
#print axioms HeaderOrigins.FinalRound.target
#print axioms HeaderOrigins.located
#print axioms HeaderOrigins.partial_write
#print axioms HeaderOrigins.partial_root
-- The declaration is read at the header entry. There is no transfer,
-- arrival, valuation or typed capture required at the writing statement.
example {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn}
    {body : Body R.BodyTy} {q e : SPt} {acts : List (Act (R.setting src))}
    {h : HeaderInfo} {st : State (R.setting src)} {r : String} {d : FormalReads}
    {decl : Tree} {tokens : List String}
    (row : FnRow R w src g body) (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : e.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (entry : R.stateAt src e = some st) (formal : (st.applyAll acts).formal? r = some d)
    (mem : decl ∈ (R.source src).decls) (kind : decl.prod = "fn_decl") (fn : readFn decl = g)
    (written : (d.parameter, tokens) ∈ writtenEffects decl "writes") :
    ∃ region ∈ d.writes, region.rowTokens = some tokens ∧
      ∃ b ∈ body.row, b.cat = .writes ∧ b.path.param = d.parameter :=
  row.header_declaration H hg name into entry formal mem kind fn written

example {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn}
    {body : Body R.BodyTy} {q e : SPt} {acts : List (Act (R.setting src))}
    {h : HeaderInfo} {st : State (R.setting src)} {r : String} {d : FormalReads}
    {path : CodePath}
    (row : FnRow R w src g body) (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : e.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (entry : R.stateAt src e = some st) (formal : (st.applyAll acts).formal? r = some d)
    (root : path.root = .refParam d.parameter)
    (source : ∀ i j f b n o, w.nodeOf.node (entryOf g) = some (i, j) →
      (R.bodies src)[i]? = some body →
      viewAt (R.functions src) (R.nodeStates src) w.views i j = some (f, b, n, o) →
      ∃ k < b.nodes.length, (⟨true, path⟩ : PathAccess) ∈ nodeContributes (R.functions src) b k) :
    ∃ region ∈ d.writes, ∃ steps, writtenAs region steps = true ∧ staticSteps steps <+: staticSteps path.steps :=
  FnRow.contribution_region row H hg name into entry formal root source

-- Index names in the declaration are the entry names at the contributing
-- node. Check the entire prefix before projecting it to static steps.
example {T K : Type} {prog : Prog T K} {self : Boundary T K} {b : BodyView T}
    {n : Nat} {path : CodePath} {x : String}
    (eff : eff2Check prog self b = none) (bound : n < b.nodes.length)
    (member : (⟨true, path⟩ : PathAccess) ∈ nodeContributes prog b n)
    (root : path.root = .refParam x) :
    ∃ w ∈ self.row, w.cat = .writes ∧ w.root = x ∧
      w.steps <+: path.steps.map (RStep.entryStep ((b.aliases.lookup n).getD [])) :=
  contribution_entry eff bound member root

#print axioms FnRow.contribution_region
#print axioms FnRow.header_declaration
#print axioms HeaderOrigins.no_edge
#print axioms HeaderOrigins.partial_formal
#print axioms PassedEntry.enter
#print axioms PassedEntry.extend

#print axioms LoopBack.passed
#print axioms loopsPassTheirEntry_of

#print axioms AtFormals.unlisted_backedge
#print axioms whole_overlay_cut
#print axioms OverlayParts.of_bare
#print axioms ValueAt.stored_whole
#print axioms AtFormals.stored_whole
#print axioms HeaderCuts.of_parts
#print axioms HeaderCuts.of_bare
#print axioms CutAt.lands
#print axioms overlay_changes
#print axioms HeaderOrigins.Contributes.declared
#print axioms listed_entry
#print axioms FnRow.listed_declared

-- A declared field covers the elements below it, also where the element
-- is known only by a prefix. A declaration deeper than the listed place
-- covers nothing, and neither does one that needs a position.
example : PathAbove [.field "slots"] { path := [.field "slots", .index "*"] } :=
  ⟨by simp, [.index "*"], rfl⟩

example : PathAbove [.field "slots"] { path := [], above := some [.field "slots", .field "left"] } :=
  ⟨by simp, [.field "left"], rfl⟩

example : ¬ PathAbove [.field "pair", .field "left"] { path := [.field "pair"] } := fun path =>
  absurd path.above.length_le (by simp [ChangedPlace.known])

example : ¬ PathAbove [.index "i"] { path := [.index "*"] } := fun path =>
  path.static "i" List.mem_cons_self

open Kernel.StateProof

-- An inactive payload at entry needs no layout hypothesis, including
-- when the two incoming versions have different names.
example {N R : PlaceSet} {o y m x : Owned} {cut : Path}
    (closed : ∀ r s, N r → N (r ++ s))
    (incoming : DiffersAt N R o y) (overlay : DiffersAt N R o m)
    (off : ¬ N (tagsTo (some o) cut)) (agree : y.at? cut = x.at? cut)
    (missing : o.at? cut = none) :
    m.at? cut = x.at? cut ∨ (Kernel.StateProof.Reaches m cut ∧ Kernel.StateProof.Reaches x cut) :=
  unlisted_cut closed incoming overlay off agree (by
    intro b _ found _
    rw [missing] at found
    cases found)

end LoopEntryCuts
