import Whitefoot.SafetyProof.HostTable
import Fixtures.FirstLaunch

namespace Probe.Review2401Client
open Kernel Kernel.CallProof Kernel.MemberEntry

-- Local copies from dfac4820c7, SourceFirst.lean. No change to either branch.
variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}

/-- One cut of the installed child's row. The launch and its prefix
share both endpoints even when the launch is the last step. -/
structure FirstCut (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId)
    (k : MemberKey) (row : Row SourcePt) where
  ms : Nat → Machine SourcePt
  p : Nat
  j : Nat
  run : RunTo (R.started src start received) env ms p
  last : ms p = m
  post : ms (j+1) = b
  st : Strand SourcePt
  g : Frame SourcePt
  es : Launch.Entries SourcePt
  cs : List Cell
  q : SourcePt
  launch : MemberLaunch (R.started src start received) env ms p j st g es cs q y k
  batch : SourceBatch (R.started src start received) (ms j) b st g es cs q
  layers : Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y
  edge : Edge (R.started src start received) env (R.judges src) (R.views src) m (ms j) b st.id y k
  values : BirthValues w src start received run launch
  answer : (R.judges src).obligations
    ((viewsAt (R.started src start received) (R.views src) m k.origin k.site).member k.index) = .proved
  child : Strand SourcePt
  f : Frame SourcePt
  lookup : b.strand? y = some child
  frames : child.frames = [f]
  t : Store
  events : List RowEvent
  path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
    b.store row t events

def HostAtFinish (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey) : Prop :=
  ∀ fn args dest ps q, ∀ c : FirstCut w src start received env m b y k
        (.finish (.host fn args false dest ps q)),
      ∃ caller offset target writes ends,
        (R.params src).target caller offset = some target ∧ target.kind = .host fn writes ends ∧
        ∀ sig ty written d, R.declaration src target.name = some (sig, ty, written) →
          (R.stateParams src).declared target.name = some d →
          DeclarationAgrees R src target sig ty written d →
          ∃ params targets, HostPassed (R.setting src) sig args ps params targets ∧
            HostSlots (R.setting src) c.child (c.child.reached dest) ty targets c.t

-- Give the actual callback its two fixed lookups, getting the slots from
-- a separately supplied host-cut proof. Test this last input below.
theorem withCut (w : Witness R)
    (checks : WaitPoints.Checks (R.code src) (R.typing src))
    (tells : ViewsTellWaits (R.code src) (R.views src))
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    (needed : ∀ fn args dest ps q, ∀ c : FirstCut w src start received env m b y k
        (.finish (.host fn args false dest ps q)),
      CutOperands R src c.child c.f c.t (.finish (.host fn args false dest ps q))) :
    HostAtFinish w src start received env m b y k := by
  intro fn args dest ps q c
  obtain ⟨a, sig, ty, written, d, params, targets, dec, state, ag, passed, _, selected⟩ :=
    c.edge.hostTable checks tells c.lookup c.frames c.path decls agree
  refine ⟨_, _, _, _, _, a.found, a.kind, ?_⟩
  intro sig' ty' written' d' dec' state' _
  cases Option.some.inj (dec.symm.trans dec')
  cases Option.some.inj (state.symm.trans state')
  refine ⟨_, _, passed, ?_⟩
  obtain ⟨_, _, _, _, decl, sel, _, slots⟩ := needed fn args dest ps q c
  rw [← (ag.host _ _ _ a.kind).1] at dec
  cases Option.some.inj (dec.symm.trans decl)
  cases Option.some.inj (selected.symm.trans sel)
  exact slots

-- Only this restricted client has both steps without an extra storage proof.
theorem bindings (w : Witness R)
    (checks : WaitPoints.Checks (R.code src) (R.typing src))
    (tells : ViewsTellWaits (R.code src) (R.views src))
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    (whole : ∀ fn args dest ps q, ∀ c : FirstCut w src start received env m b y k
        (.finish (.host fn args false dest ps q)),
      ∀ p ∈ dest :: ps, ∃ name, c.child.reached p = Place.binding (c.child.id,0) name) :
    HostAtFinish w src start received env m b y k := by
  apply withCut w checks tells decls agree
  intro fn args dest ps q c
  have all := whole fn args dest ps q c
  exact c.edge.hostSourceBindings checks tells c.lookup c.frames c.path decls agree
    (all _ List.mem_cons_self) (fun p hp => all _ (List.mem_cons_of_mem _ hp))

-- The second conjunct of HostAddress is exactly the write permission test.
example (p : Place) (allowed : List ObjId) :
    ((∃ a x, p.root = .binding a x) ∨ ∃ o ∈ allowed, p.root = .state o) ↔
      ({kind := .write, place := p} : Access).admitted allowed = true := by
  cases p with
  | mk r path => cases r <;> simp [Access.admitted]

#print axioms bindings
#print axioms Edge.hostSource
#print axioms hostSeparation
end Probe.Review2401Client
