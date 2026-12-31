import Fixtures.Review2358Reader
import Whitefoot.SafetyProof.HostFinish
import Fixtures.FirstLaunch

namespace Probe.Review2401Client
open Kernel Kernel.CallProof Kernel.MemberEntry

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}

-- Use the joined interface directly so a change to the callback is checked here.
#check Kernel.MemberEntry.sourceHostOperands
#print axioms Kernel.MemberEntry.sourceHostOperands

-- Give the actual callback its two fixed lookups, getting the slots from
-- a separately supplied host-cut proof. Test this last input below.
theorem withCut (w : Witness R)
    (single : SingleLet (R.source src))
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
  refine ⟨_, _, _, a.hostSite single (HostCut.phase c checks.formed), a.kind, a.waits, ?_⟩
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
    (single : SingleLet (R.source src))
    (checks : WaitPoints.Checks (R.code src) (R.typing src))
    (tells : ViewsTellWaits (R.code src) (R.views src))
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    (whole : ∀ fn args dest ps q, ∀ c : FirstCut w src start received env m b y k
        (.finish (.host fn args false dest ps q)),
      ∀ p ∈ dest :: ps, ∃ name, c.child.reached p = Place.binding (c.child.id,0) name) :
    HostAtFinish w src start received env m b y k := by
  apply withCut w single checks tells decls agree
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
-- Use the same witness through the general launch and first-run client.
theorem fromSource (w : Witness R)
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    (prior : BeforeLaunch w src start received env m b y k)
    {given : ReadProgram.Given} {r : ReadProgram.Parallel}
    (read : ReadProgram.readParallel given src = .ok r) (complete : r.unread = [])
    (same : R.code src = r.code)
    (permission : ∀ row, ∀ c : FirstCut w src start received env m b y k row,
      (R.views src c.g.point).permits (R.judges src) = true →
      (r.views c.g.point).permits r.judges = true)
    {val : CutValuation w src start received env m b y k} (expressions : ExpressionReading w src start received env m b y k val)
    (models : OperandModels w src start received env m b y k val)
    (sources : ReadOrigins w src start received env m b y k)
    (authority : MissAuthority w src start received env m b y k)
    (writes : WriteShapes w src start received env m b y k)
    (claims : ClaimHandles w src start received env m b y k)
    (homes : EnclosingHomes w src start received env m b y k)
    (typed : ∀ a u, R.ownType src a = some u → ∀ v, (R.setting src).typed v a = fitsTy (R.cells src) u v)
    (history : HostHistory w src start received env m b y k)
    (accepted : R.Accepts src) (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun u => ¬ Race u.trace ∧ Prior u) m)
    (birth : MemberStart (R.started src start received) env m y k b)
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (stay : MembersStayInRegion (R.code src))
    (calls : CallsDeclareWaits (R.code src).base.params (R.code src).base.source = true)
    (tells : ViewsTellWaits (R.code src) (R.views src))
    (formed : SitesFormed (R.code src))
    (members : ViewsHaveTheirMembers (R.code src) (R.judges src) (R.views src))
    (proved : (R.judges src).obligations
      ((viewsAt (R.started src start received) (R.views src) m k.origin k.site).member k.index) = .proved) :
    ∃ ms p j, ∃ run : RunTo (R.started src start received) env ms p,
      ms p = m ∧ ms (j+1) = b ∧
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y ∧
      ∃ st g es cs q, ∃ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
        SourceBatch (R.started src start received) (ms j) b st g es cs q ∧
        BirthValues w src start received run L ∧
        ∃ child f n, b.strand? y = some child ∧ child.frames = [f] ∧ f.act = (y,0) ∧
          es[k.index]?.map Prod.fst = some f.point ∧ FirstRun (R.started src start received) env b n y child f := by
  have checks : WaitPoints.Checks (R.code src) (R.typing src) :=
    ⟨(sourceBirth w accepted base names past birth).1, formed, texts, stay, calls⟩
  exact sourceFirstFromCuts w decls agree prior read complete same permission expressions models sources authority writes claims homes
    (sourceHostOperands w accepted checks tells names past read same (prepareLaunch prior) typed history)
    accepted base names past birth texts stay calls tells formed members proved

#print axioms fromSource
end Probe.Review2401Client

namespace Probe.ReviewHostStorage
open Kernel Kernel.MemberEntry

private def obj : ObjId := ([],0)
private def state : Place := ⟨.state obj, []⟩
private def start : Store := { roots := [(state.root,.owned .unit)] }
private def starter (ro : Bool) : Strand SourcePt :=
  { id := [], frames := [], holding := [obj], readOnly := ro }

-- The same initial storage and read access work in both openings.
-- Only one permits an actual host write.
example {T : Type} [DecidableEq T] (tc : TypeCells T) (t : T) :
    Occupied tc start (fun _ => some t) [] state t :=
  ⟨rfl,⟨.unit,rfl⟩,by simp⟩

#guard ({ kind := .read, place := state } : Access).admitted (starter true).reach.holding
#guard !({ kind := .write, place := state } : Access).admitted (starter true).writes
#guard ({ kind := .write, place := state } : Access).admitted (starter false).writes
example : InOpening (starter false) state := .inr ⟨obj,[],rfl,rfl,rfl⟩
example : ¬ InOpening (starter true) state := by
  rintro (⟨_,_,bad⟩ | ⟨_,_,_,_,bad⟩) <;> cases bad

-- A successful opening says nothing about a slot's continued existence.
private def part := state.below [0]
example : InOpening (starter false) part := .inr ⟨obj,[],rfl,rfl,rfl⟩
#guard !start.placeExists part

-- Even a live, writable slot at birth disappears after taking its parent.
private def array : Store := {roots := [(state.root,.owned (.fullArray [.unit]))]}
private def slot := state.below (Layout.slotPath 0)
#guard array.placeExists slot && (array.get? slot).isSome
#guard ({kind := .write, place := slot} : Access).admitted (starter false).writes
#guard match array.put state none with
  | some later => later.placeExists state && !later.placeExists slot
  | none => false

end Probe.ReviewHostStorage

namespace Probe.Review2401Client
open Kernel Kernel.MemberEntry Probe.Review2358Reader

example : HostSite params calls (point 22) 19 target := by
  obtain ⟨offset,site⟩ := HostSite.ofStage (prm := params) (source := calls) (pt := point 22)
    (caller := caller) (pi := (posInfo caller [0]).get (by rfl))
    (es := [.node "expr" [call 7], .node "expr" [call 19]]) (i := 1) (second := false)
    (e := .node "expr" [call 19]) (target := target) (trees := []) rfl rfl rfl rfl rfl
  rw [← (uniqueSite site stages.2.1).1]
  exact site

end Probe.Review2401Client
