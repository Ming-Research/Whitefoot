import Whitefoot.DescribeProof.Returns.ObservationPhysical
import Whitefoot.DescribeProof.ReferentVersions.MeasureEdits
import Whitefoot.DescribeProof.ReferentVersions.Remaining
import Whitefoot.DescribeProof.ReferentVersions.ReturnFields
import Whitefoot.DescribeProof.ReferentVersions.ReturnStores
import Whitefoot.DescribeProof.ReferentVersions.ReturnedPaths
import Whitefoot.DescribeProof.ReferentVersions.ChangedPaths
import Whitefoot.DescribeProof.ReferentVersions.CallRuns

/-! # A call's writes under the caller's typed cuts (#2263) -/

namespace ReturnedWriteCuts

open Kernel Kernel.ReferentVersions Kernel.DescribeProof Kernel.StateProof Kernel.StateProof.CallWrites

example : CallWritesUnderCuts := callWritesUnderCuts

example : LoopsPassTheirEntry → WrittenReferentsThere → TargetVersionsHeld := targetVersionsHeld

-- One source program needs only its own writes to find what they replace.
example {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (covered : StepStaysCovered) (roots : SourceRootsTyped) (ways : EveryDescribed KeepsWays)
    (selects : ReferencesSelect) (refs : ReferentsTyped) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : FilledAtSource R src env start received) (s : StrandId) (id : ActId) {g : SourceFn}
    (hg : g ∈ (R.source src).fns) {body : Body R.BodyTy} (row : FnRow R w src g body) :
    HeadersUnderCuts R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior) ∧
      CallsUnderCuts R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior) :=
  ⟨headersUnderCuts_at covered roots ways selects refs h free so filled s id hg row,
    callsUnderCuts_at covered roots ways selects refs h free so filled s id hg row⟩

#print axioms callsUnderCuts_at
#print axioms headersUnderCuts_at
#print axioms callWritesUnderCuts
#print axioms targetVersionsHeld
#print axioms called_physical
#print axioms called_spots
#print axioms called_there
#print axioms RowStart.measures_kept

-- Apply both parts at the same argument arrival. Projected writes do
-- not require validity of the parameter holder after the call.
example : EveryRun fun R src s id fn row _ _ history =>
    ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn →
    ∀ q pre post info st a1 args a2 params result v,
    SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some st → ActsTaken (R.setting src) st pre a a1 prior args →
    args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
    CallReturned (R.setting src) (st.applyAll pre) info v a1 a2 params result →
    WindowCuts row (st.applyAll pre) info v a1 ∧
    ∀ r d c old ty, (st.applyAll pre).formal? r = some d → a1.capture d = some c →
      (st.applyAll pre).rootVer r = some old → (st.applyAll pre).tyOf old = some ty →
      d.mode.isSome = true → ∀ w x, PathAt (st.applyAll pre) info v a1.store r x →
        ∃ cut, TypedCut (R.setting src) row d ty c w a2.store cut ∧ cut <+: x := by
  intro covered _ _ _ _ _ R wit permits src env start received h free m prior so s id g hg body row
    ms p a inputs within trace name q pre post info st a1 args a2 params result v into state taken hv cover ret
  refine ⟨row.windowCuts h.static hg trace name into state taken v hv cover, ?_⟩
  obtain ⟨_, row', begins⟩ := traced_start h covered free so trace within hg name
  obtain rfl := row.unique row'
  obtain ⟨edge, formed, call⟩ := call_transfer h.accepts h.reads into state
  have listed : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact edge
  have S := (begins st state).acts h.laws formed (known_along h hg listed name).2 taken ⟨v, hv⟩
  intro r d c old ty formal cap root type mode w x path
  exact S.projected_path h.laws (row.selected h hg listed name) call cover ret formal cap root type mode w path

#print axioms Kernel.ReferentVersions.RowStart.return_writes
#print axioms Kernel.ReferentVersions.return_shapes
#print axioms Kernel.ReferentVersions.returned_field_cut
#print axioms Kernel.ReferentVersions.RowStart.field_or_measure
#print axioms Kernel.ReferentVersions.RowStart.written_path
#print axioms Kernel.ReferentVersions.RowStart.projected_path
#print axioms Kernel.ReferentVersions.RowStart.returned_path

#print axioms Kernel.ReferentVersions.mixed_differences
#print axioms Kernel.ReferentVersions.takes_returned_path

-- A descendant of another written path cannot be a second outermost
-- replacement. The original PathAt and Mixed comparisons still see it.
example {Q : Path → Prop} {w x : Owned} {a b : Path}
    (parent : Q a) (pre : a <+: b) (ne : a ≠ b) : ¬ DifferingWrite Q w x b :=
  fun diff => ne (diff.2.1 a parent pre)

example {Q : Path → Prop} {w x : Owned} {p : Path}
    (left : w.at? p = none) (right : x.at? p = none) : ¬ DifferingWrite Q w x p :=
  fun diff => diff.2.2 (left.trans right.symm)

example {Q : Path → Prop} {w x value : Owned} {p : Path}
    (written : Q p) (first : ∀ z, Q z → z <+: p → z = p)
    (left : w.at? p = none) (right : x.at? p = some value) : DifferingWrite Q w x p :=
  ⟨written, first, by rw [left, right]; simp⟩

example {w x : Owned} {p q : Path} (pre : p <+: q) (same : w.at? p = x.at? p) :
    w.at? q = x.at? q := by
  obtain ⟨tail, rfl⟩ := pre
  rw [rel_at?_append, rel_at?_append, same]

end ReturnedWriteCuts

namespace ReturnedWriteCuts

open Kernel Kernel.ReferentVersions

-- Include the length word itself in a chain that permits layout edits.
example {T : Type} [DecidableEq T] {tc : TypeCells T} {rt : Root → Option T}
    {k : StoreEdits.Limits} {s t : Store} {c : Place} {b u : T}
    (chain : StoreEdits.Chain k tc rt s t) (kept : k.kept (c.below [Layout.len]))
    (addr : RowEdit.addressTy tc s rt c = some b) (elem : tc.elem b = some u) :
    RowEdit.addressTy tc t rt c = some b ∧
      ownedAt t (c.below [Layout.len]) = ownedAt s (c.below [Layout.len]) :=
  support_chain chain kept addr elem (by decide)

#print axioms Kernel.ReferentVersions.support_machine_end

end ReturnedWriteCuts

namespace ReturnedWriteCuts

open Kernel Kernel.ReferentVersions Kernel.DescribeProof

private def nonWriting {σ : StateSetting} (acts : List (Act σ)) : Prop :=
  ∀ op ∈ acts, match op with | .write .. | .through .. => False | _ => True

private theorem nonWriting_no_through {σ : StateSetting} {acts : List (Act σ)}
    (quiet : nonWriting acts) : ∀ ref path wk ver, Act.through ref path wk ver ∉ acts := by
  intro ref path wk ver mem
  exact quiet _ mem

example {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {g : SourceFn} {body : Body R.BodyTy} {id : ActId} {p : SPt}
    {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
    {acts : List (Act (R.setting src))} {prior out : SValuation → Prop} {v : SValuation}
    (h : DescribePremises w permits src env start received)
    (S : RowStart (knownOf R src g) body id st a)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (listed : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st acts a b prior out)
    (noWrite : nonWriting acts)
    (inputValue : out v) (cover : CoversUnder (R.setting src) (st.applyAll acts) b v)
    {r : String} {d : FormalReads} {z : Place} {keys : List Place}
    (formal : (st.applyAll acts).formal? r = some d) (cap : b.capture d = some (.ref z keys))
    (path : Path) : ownedAt b.store (z.below path) = ownedAt a.store (z.below path) :=
  S.argument_contents h hg name listed taken (nonWriting_no_through noWrite) inputValue cover formal cap path

-- Direct stores, including moves of arguments, remain allowed.
example {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {g : SourceFn} {body : Body R.BodyTy} {id : ActId} {p : SPt}
    {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
    {acts : List (Act (R.setting src))} {prior out : SValuation → Prop} {v : SValuation}
    (h : DescribePremises w permits src env start received)
    (S : RowStart (knownOf R src g) body id st a)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (listed : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st acts a b prior out)
    (noThrough : ∀ ref path wk ver, Act.through ref path wk ver ∉ acts)
    (inputValue : out v) (cover : CoversUnder (R.setting src) (st.applyAll acts) b v)
    {r : String} {d : FormalReads} {z : Place} {keys : List Place}
    (formal : (st.applyAll acts).formal? r = some d) (cap : b.capture d = some (.ref z keys))
    (path : Path) : ownedAt b.store (z.below path) = ownedAt a.store (z.below path) :=
  S.argument_contents h hg name listed taken noThrough inputValue cover formal cap path

#print axioms Kernel.ReferentVersions.RowStart.argument_contents

end ReturnedWriteCuts
