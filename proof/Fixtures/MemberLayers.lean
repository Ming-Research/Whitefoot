import Whitefoot.ReadProgram.Parallel.Defs
import Whitefoot.SafetyProof.SourceBirth
import Whitefoot.SafetyProof.MemberLayers

namespace Probe.MemberLayers
open Kernel

variable {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember}
  {p first : SPos}

/-- A later statement starts at the first statement, even inside a
member whose own entry removed invariants. -/
example {i : Into (siteStateSetting src) SPt} (later : first ≠ p)
    (found : (soloCode prm src f outer).table.lookup { fn := f.name, pos := p } = some i) :
    (soloCode prm src f (outer ++ [.statement first p])).table.lookup { fn := f.name, pos := p } =
      some (.step { fn := f.name, pos := first } []) :=
  MemberEntry.statementEntry later found

example {e : SPt} {acts : List (Act (siteStateSetting src))} {h : HeaderInfo}
    (found : (soloCode prm src f outer).table.lookup { fn := f.name, pos := p, tag := "header" } =
      some (.header e acts h)) :
    let c := soloCode prm src f (outer ++ [.iteration p])
    let q : SPt := { fn := f.name, pos := p, tag := "header" }
    c.table.lookup q = some (.header e acts { h with writes := [], summaries := [], invariants := [] }) ∧
      c.nexts.lookup q = none :=
  MemberEntry.iterationEntry found

end Probe.MemberLayers

namespace Probe.MemberLayers
open Kernel

/-- Even a single scaled step needs a matching history in the entered
code. Missing histories cannot discharge the obligation vacuously. -/
example {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember}
    {m : SoloMember} {st : State (siteStateSetting src)} {place : PlaceKind} {n : Nat}
    {goal : Stated} {steps : List ProofUse}
    (scaled : steps.any (fun | .scaled .. => true | _ => false) = true)
    (derived : siteDerivationFor src (soloCode prm src f (outer ++ [m])) st
      (.holds place n goal (some steps)) = true) :
    ∃ made, derivesWith src made st (.holds place n goal (some steps)) = true := by
  obtain ⟨⟨made,found⟩,all⟩ := MemberEntry.scaledHistory scaled derived
  exact ⟨made, all made found⟩

end Probe.MemberLayers

namespace Probe.MemberLayers
open Kernel Kernel.CallProof Kernel.MemberEntry

variable {code : Started SiteCode} {env : Env} {Q : Type} {J : Judges Q}
  {views : SourcePt → SiteView Q} {ms : Nat → Machine SourcePt} {p i j : Nat}
  {st t : Strand SourcePt} {g f : Frame SourcePt} {es entries : Launch.Entries SourcePt}
  {cs cells : List Cell} {q next : SourcePt} {z y : StrandId} {l k : MemberKey}
  (run : RunTo code env ms p)
  (outer : MemberLaunch code env ms p i t f entries cells next z l)
  (inner : MemberLaunch code env ms p j st g es cs q y k)
  (earlier : i < j) (below : z <+: y)

include run outer inner earlier below in
example (formed : SitesFormed code.code) (read : ViewsHaveTheirMembers code.code J views)
    (layers : Layers code env J views ms p j y) :
    J.obligations ((views f.point).member l.index) = .proved ∧
    J.obligations ((viewsAt code views (ms p) k.origin k.site).member k.index) = .proved := by
  have a := layerJudgment run layers inner.begins.lt outer (Nat.le_of_lt earlier) below formed read
  have b := layerJudgment run layers inner.begins.lt inner (Nat.le_refl _) (by exact ⟨[], by simp⟩) formed read
  exact ⟨a.1, b.2⟩

open Kernel.ReadProgram in
include run outer inner earlier below in
example {input : Kernel.ReadProgram.Given} {src : SourceProgram} {r : Parallel}
    (read : readParallel input src = .ok r) (complete : r.unread = [])
    (same : code.code = r.code) (layers : Layers code env r.judges r.views ms p j y) :
    (∃ site fn m, Indexed r.code f.point site l.index fn m ∧
      (context r.code site fn m).proved = true) ∧
    ∃ site fn m, ∃ xs : List (Kernel.ReadProgram.MemberAccess (Loc Ty)), Indexed r.code g.point site k.index fn m ∧
      (context r.code site fn m).proved = true ∧ r.accesses site k.index = some xs ∧
      ∀ a ∈ xs, a.foot.use.writes = true →
        ∃ b ∈ ((viewsAt code r.views (ms p) k.origin k.site).member k.index).accesses,
          nodeKey r.calls fn.name a = some (viewKey b) ∧
          ∃ pos ∈ m.positions fn, b ∈ (context r.code site fn m).statementAccesses pos := by
  obtain ⟨s, fn, m, _, idx, proved, _⟩ :=
    layerSource read complete same run layers inner.begins.lt outer (Nat.le_of_lt earlier) below
  obtain ⟨t, body, n, xs, here, ok, got, each⟩ :=
    layerSource read complete same run layers inner.begins.lt inner (Nat.le_refl _) ⟨[], by simp⟩
  refine ⟨⟨s, fn, m, idx, proved⟩, t, body, n, xs, here, ok, got, ?_⟩
  intro a mem write
  obtain ⟨b, listed, key, origin⟩ := each a mem
  exact ⟨b, listed, key, origin write⟩

/- Reject either missing permission at its actual frame, with both
launches and the other site's permission still present. -/
include run outer inner earlier below in
example (missing : (views f.point).permits J = false) (_kept : (views g.point).permits J = true) :
    ¬ Layers code env J views ms p j y := by
  intro layers
  have ok := layerPermission run layers inner.begins.lt outer (Nat.le_of_lt earlier) below
  rw [missing] at ok
  contradiction

include run inner in
example (missing : (views g.point).permits J = false) (_kept : (views f.point).permits J = true) :
    ¬ Layers code env J views ms p j y := by
  intro layers
  have ok := layerPermission run layers inner.begins.lt inner (Nat.le_refl _) (by exact ⟨[], by simp⟩)
  rw [missing] at ok
  contradiction

end Probe.MemberLayers

namespace Probe.MemberLayers
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- Start before any enclosing member edits the table. The selected
iteration retains the counted descriptor but has no sequential edge. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) {fn : SourceFn}
    (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (header : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h)) :
    let pt : SPt := {fn := fn.name, pos := site.first, tag := "header"}
    let read := soloCode code.code.base.params code.code.base.source fn
    (∃ before, (read site.outer).table.lookup pt = some (.header e acts before) ∧
      before.counted = h.counted ∧ before.invariants.Sublist h.invariants) ∧
    (read (site.outer ++ [.iteration site.first])).table.lookup pt =
      some (.header e acts {h with writes := [], summaries := [], invariants := []}) ∧
    (read (site.outer ++ [.iteration site.first])).nexts.lookup pt = none := by
  obtain ⟨_, _, _, result⟩ := launchedHeader L atSite loop found header
  exact result

end Probe.MemberLayers

namespace Probe.MemberLayers
open Kernel

variable {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember}
  {st : SiteState src} {acts : List (Act (siteStateSetting src))} {inv : LocalInvariant}
  {steps : List ProofUse}

/-- Even if another invariant uses a product, this transfer uses no product
history. In particular this covers an explicitly empty list of steps. -/
example (site : String) (cert : inv.certificate = some steps)
    (plain : steps.any (fun | .scaled .. => true | _ => false) = false) :
    State.localInvariant (siteDerivationFor src (soloCode prm src f ms)) (siteActs st acts) inv site =
      State.localInvariant (siteDerives src) (siteActs st acts) inv site :=
  MemberEntry.unscaledTransfer _ _ _ _ cert plain

/-- The history comes from after this edge's site acts, including any
new operation facts. A successful check of the selections alone cannot suffice. -/
example (cert : inv.certificate = some steps)
    (scaled : steps.any (fun | .scaled .. => true | _ => false) = true)
    (accepted : (owedAtInvariant inv).all
      (siteDerivationFor src (soloCode prm src f ms) (siteActs st acts)) = true) :
    ∃ made, (productHistory (siteActs st acts), made) ∈ (siteProducts src (soloCode prm src f ms)).get ∧
      derivesWith src made (siteActs st acts)
        (.holds .localInvariant inv.proofOffset (.rel inv.rel) (some steps)) = true := by
  obtain ⟨⟨made, mem⟩, all⟩ := MemberEntry.scaledTransfer cert scaled accepted
  exact ⟨made, mem, all made mem⟩

end Probe.MemberLayers
