import Whitefoot.DescribeProof.ReferentVersions.InPlace
import Fixtures.InPlaceMoments
import Fixtures.ReferentVersions

/-!
# Parameter reads while waiting and after a call (#2199)

The same formation is needed before the holder read and after the place
evaluation. It can borrow the whole root. A waiting handle has no premise
about other strands holding the object. A guard emits no row events.
-/

namespace ParameterReads

open Kernel

section Waiting

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {callers : List (Frame SourcePt)} {o : ObjId} {header : Atomic}
  {seen : List (Held × Nat)} {next : SourcePt}
  (all : EvaluatingParametersValid R src env start m prior)
  (live : m.ended = none) (found : m.strand? s = some strand) (idle : strand.pending = [])
  (mode : strand.mode = .atomic o header seen next) (frames : strand.frames = f :: callers)

include all live found idle mode frames

example {acc later st a held v} (versions : ReferentVersionsHeld R src env start m prior)
    (row : InRow R src m prior s f acc later st a held) :
    held v → CoversUnder (R.setting src) st a v → ReferentsHeld (R.setting src) st v a later :=
  (all.waiting live found idle mode frames).referentsHeld row versions

example {acc st a held v} {name r : String} {path : SPath} {later : List (Act (R.setting src))}
    (row : InRow R src m prior s f acc (.read name r path :: later) st a held) :
    held v → CoversUnder (R.setting src) st a v →
    formalValid st a r = true :=
  fun holds covers => ((all.waiting live found idle mode frames).atCut row holds covers).read List.mem_cons_self

example {rd : ActReads (R.setting src)} {name p fuel steps q r ty extent later st a held b out v}
    (place : placeActs rd name fuel p = some (steps, q))
    (row : InRow R src m prior s f [] (steps ++ .form name r [] ty extent :: later) st a held)
    (taken : ActsTaken (R.setting src) st steps a b held out)
    (valid : ValidWith m s f.readAct [] (st.applyAll steps) b) :
    out v → CoversUnder (R.setting src) (st.applyAll steps) b v →
    formalValid st a r = true ∧ formalValid (st.applyAll steps) b r = true :=
  (all.waiting live found idle mode frames).formBoth place row taken valid

end Waiting

open Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

/-- Decide the inputs at the second transfer for a call on values.
The result must be the one the operation actually returned. -/
def resumed {σ : StateSetting} (st : State σ) (info : CallInfo σ) (a : ArrivalAt σ)
    (v w : SValuation) (result : Owned) : Bool :=
  info.refs.isEmpty && coversB st a v && keepsB st (placed v a) w &&
    sameHeld (contentIn (evalAll σ w (callContinuation σ st info)) info.result) (some (.owned result))

theorem resumed_sound {σ : StateSetting} {st : State σ} {info : CallInfo σ} {a b : ArrivalAt σ}
    {v w : SValuation} {result : Owned} (yes : resumed st info a v w result = true) :
    FromCall st info a b (.owned result) (fun u => u = placed v a) w := by
  simp only [resumed, Bool.and_eq_true, List.isEmpty_iff] at yes
  obtain ⟨⟨⟨refs, covers⟩, keeps⟩, returns⟩ := yes
  refine ⟨⟨_, rfl, coversB_sound covers, keepsB_sound keeps⟩, sameHeld_eq returns, ?_⟩
  have written : callWritten σ st info = st := by
    unfold callWritten
    rw [DescribeProof.InPlaceCalls.writes_none refs]
    rfl
  intro n mem fresh
  rw [written] at mem
  rw [StateProof.has_of_mem mem] at fresh
  cases fresh

def indexed (rhs : String) : String :=
  program ("fn fill(r: &u64, n: u64) -> made: u64 reads(r) contract {\n" ++
    "  requires r^ == 1_u64;\n} {\n  let xs = array_filled::<u64, 3>(value: 0_u64);\n" ++
    "  set xs[r^] = " ++ rhs ++ ";\n  return xs[1_u64];\n}\n\n")
    ["  let i = 1_u64;", "  let x = fill(r: &i, n: 1_u64);", "  let y = x;"]

/-- The declared arithmetic operation of the source fixture, with a
setting that reads the actual trace. -/
def reading (tree : Tree) : SourceStateParams (tracedOf (typeDeclsOf tree)) :=
  { tracedParams tree with
    declared := fun x => ((InPlaceResults.reading tree).declared x).map fun d =>
      { params := d.params, contract := d.contract, ctx := { params := d.ctx.params, results := d.ctx.results },
        resultTy := d.resultTy } }

/-- Stop immediately before the holder read. Look at its pending read
of the referent, then take just the holder read and check again. -/
def preRead {d : TypeDecls} (later : SValuation) (st : State (tracedOf d)) (a : ArrivalAt (tracedOf d))
    (v : SValuation) (acts : List (Act (tracedOf d))) : Bool := Id.run do
  let mut now := st
  let mut b := a
  let mut u := v
  for (act, j) in acts.zipIdx do
    let tail := acts.drop (j + 1)
    if let .read _ holder [] := act then
      if let .read _ root [] :: _ := tail then
        if let some formal := now.formal? root then
          if formal.parameter == holder then
            let some p := b.place holder | return false
            let ended := { b with history := b.history.push ⟨[], .scopeEnd [p.root], [], false⟩ }
            let some (c, w) := takeActsWith recorded later now [act] b u | return false
            let atRead := now.perform act
            return coversB now b u && formalValid now b root && !formalValid now ended root &&
              coversB atRead c w && formalValid atRead c root && ReferentVersions.contentB atRead w root
    let some (c, w) := takeActsWith recorded later now [act] b u | return false
    now := now.perform act
    b := c
    u := w
  return false

def checkIndex (called : Bool) : Except String Unit := do
  let text := indexed (if called then "wrapped(a: n, b: 2_u64)" else "3_u64")
  let some tree := treeOf text | throw "indexed assignment did not parse"
  let sp := reading tree
  let src := readSource tree
  let prm := InPlaceResults.params
  let code : SourceCode := { source := src, params := prm }
  let sym := Kernel.srcCode prm sp src
  let F : FactsSpec (tracedOf (typeDeclsOf tree)) :=
    { src, sym, derives := ObligationProblem.derives, hist := fun t => t, referent := referentBinding }
  let bad := runProblemsOf code F ++ codeProblems prm src sym F.derives
  unless bad.isEmpty do throw s!"indexed assignment: {repr bad}"
  let ks := RowActsInstances.Destructuring.carried code F
  let run : Followed := { d := typeDeclsOf tree, prm, params := sp, src, sym, carries := ks }
  let points := ks.filterMap fun k => (atPoint k.prev).map (k, ·)
  let some ((k, f), (end_, g)) := (points.zip points.tail).find? (fun ((_, f), (_, _)) =>
      f.point.fn == "fill" && f.point.pos == [1] && f.point.phase == 0)
    | throw "no indexed assignment"
  let some fn := src.fn? f.point.fn | throw "no fill"
  let [edge] := (symEdgesOf prm sp src fn f.point).filter (·.dst == g.point) | throw "no unique assignment edge"
  let st ← run.stateOf f
  let a := run.read k f
  let v := run.value k f
  let later := run.value end_ g
  if !called then
    unless edge.call.isNone && preRead later st a v edge.acts do throw "missing point read"
    return ()
  let some c := edge.call | throw "missing arithmetic call"
  let some strand := k.prev.strand? [] | throw "missing strand"
  let some (store, own, result, _) := InPlaceMoments.evaluated code sp k.prev strand f
    | throw "missing operation result"
  let some (b, u) := takeActsWith recorded later st edge.acts a v | throw "argument acts failed"
  let history := (k.prev.afterRow [] store own).trace
  unless EntryReturnInstances.sameStore b.store store && history.size > a.history.size do
    throw "the operand read did not give the call store and extend the trace"
  let args := st.applyAll edge.acts
  let next := callContinuation _ args c.info
  let returned := { b with history }
  let w := placed ((renewed args u later).supply [(c.info.result, some (.owned result))]) returned
  unless resumed args c.info b u w result && !resumed args c.info b u w (InPlaceMoments.other result) do
    throw "the result does not identify the continuation"
  unless next.nodes.length > args.nodes.length && !args.has c.info.result && next.has c.info.result &&
      coversB next returned w && preRead later next returned w c.after do
    throw "missing continuation read"

#eval show IO Unit from do
  for called in [false, true] do
    if let .error e := checkIndex called then throw (IO.userError s!"called={called}: {e}")

end ParameterReads
