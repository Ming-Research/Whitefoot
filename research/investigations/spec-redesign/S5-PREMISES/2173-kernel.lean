import Lean
import Whitefoot.SyntaxProof.WorkedData
import Fixtures.ProgramCorrespondence

/-! W2173. Can the kernel evaluate `checksPass` for a complete source?

`lift` copies a definition and everything it calls, with the parser, the
derivation of a rebuilt declaration and four searches defined by
`partial_fixpoint` as parameters. The copies then run on supplied trees and
on bounded searches, which are proved equal to the searches they stand for.
`kernel%` reports what the kernel makes of a Boolean, or where it stops.
2173.md, "What the kernel can evaluate", gives the results. -/

open Lean Meta Elab
namespace KB
abbrev Memo := NameMap Bool
partial def mentions (stops : List Name) (c : Name) : StateRefT Memo MetaM Bool := do
  if stops.contains c then return true
  if let some b := (← get).find? c then return b
  let root := c.getRoot
  unless root == `Kernel || root == `_private || root == `ProgramReader || root == `KB do return false
  modify (·.insert c false)
  let some (.defnInfo d) := (← getEnv).find? c | return false
  let mut r := false
  for u in d.value.getUsedConstants ++ d.type.getUsedConstants do
    if ← mentions stops u then r := true
  modify (·.insert c r)
  return r
structure St where
  memo : Memo := {}
  names : NameMap Name := {}
partial def lift (stops : List Name) (c : Name) : StateRefT St MetaM Name := do
  if let some n := (← get).names.find? c then return n
  let .defnInfo d ← getConstInfo c | throwError "not a definition {c}"
  let decls ← stops.mapM fun s => do return (s.componentsRev.head!, (← getConstInfo s).type)
  let mut map : NameMap Name := {}
  for u in d.value.getUsedConstants ++ d.type.getUsedConstants do
    unless stops.contains u do
      let (b, m) ← (mentions stops u).run (← get).memo
      modify fun s => { s with memo := m }
      if b then map := map.insert u (← lift stops u)
  let found := map
  let over (e : Expr) (close : Array Expr → Expr → MetaM Expr) := withLocalDeclsDND decls.toArray fun xs => do
    close xs <| e.replace fun e => match e with
      | .const n us =>
        if let some i := stops.idxOf? n then some xs[i]!
        else (found.find? n).map fun n' => mkAppN (.const n' us) xs
      | _ => none
  let value ← over d.value fun xs e => mkLambdaFVars xs e
  let type ← over d.type fun xs e => mkForallFVars xs e
  IO.eprintln s!"lifting {c}"
  let n := `KB.lifted ++ (privateToUserName c)
  addDecl (.defnDecl { name := n, levelParams := d.levelParams, type, value, hints := d.hints, safety := .safe })
  modify fun s => { s with names := s.names.insert c n }
  return n
partial def drill (e : Expr) (n : Nat) : MetaM Unit := do
  if n == 0 then return
  let e ← match Kernel.whnf (← getEnv) (← getLCtx) e with
    | .ok e => pure e
    | .error _ => logInfo "kernel error"; return
  let show' (e : Expr) := withOptions (fun o => (o.set `pp.maxSteps (400 : Nat)).set `pp.proofs false) do
    let f ← ppExpr e
    let s := (toString f)
    logInfo m!"{(s.take 900).toString}"
  let head := e.getAppFn
  match head with
  | .proj _ _ s => logInfo m!"projection of"; drill s (n-1)
  | .const c _ =>
    let some i := (← getEnv).find? c | return
    match i with
    | .ctorInfo _ => logInfo m!"constructor {c}"
    | .recInfo r =>
      let k := r.getMajorIdx
      logInfo m!"recursor {c}"
      if h : k < e.getAppArgs.size then
        if c == ``Acc.rec then
          show' e.getAppArgs[0]!
          show' e.getAppArgs[r.numParams+1]!
          return
        drill e.getAppArgs[k] (n-1)
    | .quotInfo _ => logInfo m!"quot {c}"; show' e; if let some a := e.getAppArgs[5]? then drill a (n-1)
    | _ => logInfo m!"stuck at {c}"; show' e
  | _ => logInfo "other head"; show' e

open Kernel Kernel.ReadProgram in
def stopNames : List Name := [``ReadRecords.treeOf, ``Kernel.derive, ``SiteTypes.collect, ``releaseSearch, ``Carrying.reached, ``BoundaryGraph.walk]
elab "lift " cs:ident* : command => Command.liftTermElabM do
  let mut s : St := {}
  for c in cs do
    let c ← realizeGlobalConstNoOverload c
    let (_, s') ← (lift stopNames c).run s
    s := s'
  logInfo m!"{(s.names.foldl (fun k _ _ => k + 1) 0 : Nat)} definitions"
elab "kernel% " t:term : command => Command.liftTermElabM do
  let e ← instantiateMVars (← Term.elabTermAndSynthesize t none)
  let t0 ← IO.monoMsNow
  let r := Kernel.whnf (← getEnv) (← getLCtx) e
  let r ← match r with
    | .ok r => pure r
    | .error _ => logInfo "kernel error"; return
  let t1 ← IO.monoMsNow
  if r.isConstOf ``Bool.true || r.isConstOf ``Bool.false then logInfo m!"{t}: {r} in {t1 - t0} ms"
  else
    logInfo m!"{t}: stopped after {t1 - t0} ms"
    drill r 60
end KB
namespace KB
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

/-! Bounded walks -/
section
variable {α : Type} [BEq α]
def boundCollect (next : Ty → List Ty) : Nat → List Ty → List Ty → Option (Option (List Ty))
  | 0, _, _ => none
  | n+1, seen, pending => match pending.dropWhile seen.contains with
    | [] => some (some seen)
    | t :: rest => boundCollect next n (t :: seen) (next t ++ rest)
end
theorem collect_of (next : Ty → List Ty) : ∀ n seen pending r, boundCollect next n seen pending = some r →
    SiteTypes.collect next seen pending = r := by
  intro n
  induction n with
  | zero => intro _ _ _ h; cases h
  | succ n ih =>
    intro seen pending r h
    rw [SiteTypes.collect]
    unfold boundCollect at h
    split at h
    · rename_i e; rw [e]; exact Option.some.inj h
    · rename_i e; rw [e]; exact ih _ _ _ h
theorem reached_of (next : Ty → List Ty) : ∀ n seen pending r, boundCollect next n seen pending = some r →
    Carrying.reached next seen pending = r := by
  intro n
  induction n with
  | zero => intro _ _ _ h; cases h
  | succ n ih =>
    intro seen pending r h
    rw [Carrying.reached]
    unfold boundCollect at h
    split at h
    · rename_i e; rw [e]; exact Option.some.inj h
    · rename_i e; rw [e]; exact ih _ _ _ h
def boundRelease (inv : Inventory) (ctx : List Bound) : Nat → List Ty → List Ty → Option (Option Bool)
  | 0, _, _ => none
  | n+1, seen, pending => match pending.dropWhile seen.contains with
    | [] => some (some false)
    | t :: rest => if releaseAction inv ctx t then some (some true)
      else boundRelease inv ctx n (t :: seen) (holdingStepTys inv t ++ rest)
theorem release_of (inv : Inventory) (ctx : List Bound) : ∀ n seen pending r, boundRelease inv ctx n seen pending = some r →
    releaseSearch inv ctx seen pending = r := by
  intro n
  induction n with
  | zero => intro _ _ _ h; cases h
  | succ n ih =>
    intro seen pending r h
    rw [releaseSearch]
    unfold boundRelease at h
    split at h
    · rename_i e; rw [e]; exact Option.some.inj h
    · rename_i t rest e
      rw [e]
      dsimp only at h ⊢
      split at h
      · rename_i y; rw [ite_eq_left y]; exact Option.some.inj h
      · rename_i y; rw [ite_eq_right y]; exact ih _ _ _ h
open BoundaryGraph in
def boundWalk (b : Built) : Nat → List (Key × Links) → List Key → Option (Option (List (Key × Links)))
  | 0, _, _ => none
  | n+1, seen, pending => match pending.dropWhile (fun k => seen.any (·.1 == k)) with
    | [] => some (some seen)
    | k :: rest => match (match k with | .inl t => below b t | .inr a => binding b a) with
      | none => some none
      | some l => boundWalk b n ((k, l) :: seen) (targets l ++ rest)
theorem walk_of (b : Built) : ∀ n seen pending r, boundWalk b n seen pending = some r →
    BoundaryGraph.walk b seen pending = r := by
  intro n
  induction n with
  | zero => intro _ _ _ h; cases h
  | succ n ih =>
    intro seen pending r h
    rw [BoundaryGraph.walk]
    unfold boundWalk at h
    split at h
    · rename_i e; rw [e]; exact Option.some.inj h
    · rename_i k rest e
      rw [e]
      dsimp only at h ⊢
      cases k <;> dsimp only at h ⊢ <;> split at h <;> rename_i f <;> rw [f]
      all_goals first | exact Option.some.inj h | exact ih _ _ _ h

def collect1 : (Ty → List Ty) → List Ty → List Ty → Option (List Ty) := fun next seen pending =>
  match boundCollect next 256 seen pending with | some r => r | none => SiteTypes.collect next seen pending
def reached1 : (Ty → List Ty) → List Ty → List Ty → Option (List Ty) := fun next seen pending =>
  match boundCollect next 256 seen pending with | some r => r | none => Carrying.reached next seen pending
def release1 : Inventory → List Bound → List Ty → List Ty → Option Bool := fun inv ctx seen pending =>
  match boundRelease inv ctx 256 seen pending with | some r => r | none => releaseSearch inv ctx seen pending
def walk1 : Built → List (BoundaryGraph.Key × BoundaryGraph.Links) → List BoundaryGraph.Key → Option (List (BoundaryGraph.Key × BoundaryGraph.Links)) := fun b seen pending =>
  match boundWalk b 256 seen pending with | some r => r | none => BoundaryGraph.walk b seen pending
theorem collect1_eq : SiteTypes.collect = collect1 := by
  funext next seen pending
  unfold collect1
  split
  · exact collect_of _ _ _ _ _ ‹_›
  · rfl
theorem reached1_eq : Carrying.reached = reached1 := by
  funext next seen pending
  unfold reached1
  split
  · exact reached_of _ _ _ _ _ ‹_›
  · rfl
theorem release1_eq : releaseSearch = release1 := by
  funext inv ctx seen pending
  unfold release1
  split
  · exact release_of _ _ _ _ _ _ ‹_›
  · rfl
theorem walk1_eq : BoundaryGraph.walk = walk1 := by
  funext b seen pending
  unfold walk1
  split
  · exact walk_of _ _ _ _ _ ‹_›
  · rfl

end KB
namespace KB
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

open Kernel.SafetyControls (headersPass isAccept)
deriving instance DecidableEq for Tok
local instance typesEq : DecidableEq Ty := Ty.decEq
def builtTrees (p : SourceProgram) : List Tree :=
  let us := unitsOf (partsOf (inputs p none 64) p)
  (builtUnits (spreadOf p us) us).filterMap (·.2)
def parses (table : List (Bytes × List CTree)) : RecordKind → Bytes → Option Tree := fun k bs =>
  match k with
  | .source => match table.find? (·.1 == bs) with
    | some (_, t) => (CTree.toTreeList t).head?
    | none => ReadRecords.treeOf k bs
  | _ => ReadRecords.treeOf k bs
def pieces (table : List CTree) : String → List Tok → Except SyntaxFailure Tree := fun s ts =>
  match (CTree.toTreeList table).find? (fun t => t.prod == s && decide (t.tokens = ts)) with
  | some t => .ok t
  | none => derive s ts
def stageA (p : SourceProgram) : Bool := complete (inputs p none 64) p
def stageA1 (p : SourceProgram) : Bool := (readParallel (inputs p none 64) p).toOption.any fun r => r.unread.isEmpty
def stageA2 (p : SourceProgram) : Bool := (project (inputs p none 64) p).memberFailures.isSome
def stageA3 (p : SourceProgram) : Bool := let r := project (inputs p none 64) p; certificatesRead r.built r.outer r.code.base.params
def stageA4 (p : SourceProgram) : Bool := (project (inputs p none 64) p).declarationsFit
def stageA5 (p : SourceProgram) : Bool := (project (inputs p none 64) p).referencesFit
def stageB (p : SourceProgram) : Bool := hostRecords p && selectedComposition (inputs p none 64) p
def stageC (p : SourceProgram) : Bool := ((R p).invariantFailures p).isEmpty
def stageD (p : SourceProgram) : Bool := let a := R p; isAccept (Modules.check a.moduleParams (a.fuel p) a.select a.judgments a.instances a.suppliedDecl (a.modules p))
def stageE (p : SourceProgram) : Bool := let a := R p; letI := a.bodyTypes p; accepted (a.cells p) (a.answers p) (a.bodies p)
def stageF (p : SourceProgram) : Bool := let a := R p; letI := a.bodyTypes p; ((a.functions p).all fun f => (fnCheck (a.functions p) (a.nodeStates p f.name) f).isNone)
def stageG (p : SourceProgram) : Bool := let a := R p; let c := a.symbolic p; let st := statesOf c (a.derives p); (incompleteFlow (a.params p) (a.source p) c st).isEmpty
def stageH (p : SourceProgram) : Bool := let a := R p; let c := a.symbolic p; let st := statesOf c (a.derives p); (missingCalls (a.params p) (a.stateParams p) (a.source p) c).isEmpty && (unformedCalls c st).isEmpty && (unformedSteps c (a.derives p) st).isEmpty
def stageI (p : SourceProgram) : Bool := let a := R p; let c := a.symbolic p; headersPass c (a.derives p) && (callRejections c (a.derives p)).isEmpty
def stageJ (p : SourceProgram) : Bool := let a := R p; let c := a.symbolic p; (stateRejections (a.stateParams p) (a.source p) c (a.derives p)).isEmpty
def stageK (p : SourceProgram) : Bool := let a := R p; (sourceRejections (a.params p) (a.source p) (a.typing p)).isEmpty
def stageL (p : SourceProgram) : Bool := let a := R p; (a.certified p).all fun l => ((a.judges p).certificate l).isNone
end KB
namespace KB.Lone
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
def text := "fn main() -> result: unit pure {\n  return unit;\n}\n"
def bytes : Bytes := nats% bytesOf text
def src : SourceProgram := { bundle text with records := [(([], "main.wf"), .source, bytes)] }
def tree : List CTree := lit% CTree.ofTreeList (ReadRecords.treeOf .source (bytesOf text)).toList
def built : List CTree := lit% CTree.ofTreeList (builtTrees (bundle text))
#eval (built.length, [stageA src, stageB src, stageC src, stageD src, stageE src, stageF src, stageG src, stageH src, stageI src, stageJ src, stageK src, stageL src])
end KB.Lone
namespace KB.Ref
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
def text := "fn main(a: &u64) -> result: u64 reads(a) {\n  return a^;\n}\n"
def bytes : Bytes := nats% bytesOf text
def src : SourceProgram := { bundle text with records := [(([], "main.wf"), .source, bytes)] }
def tree : List CTree := lit% CTree.ofTreeList (ReadRecords.treeOf .source (bytesOf text)).toList
def built : List CTree := lit% CTree.ofTreeList (builtTrees (bundle text))
#eval (built.length, [stageA src, stageB src, stageC src, stageD src, stageE src, stageF src, stageG src, stageH src, stageI src, stageJ src, stageK src, stageL src])
end KB.Ref
namespace KB
open Kernel Kernel.ReadProgram
lift stageA1
#eval IO.eprintln "Lone"
kernel% (KB.lifted.KB.stageA1 (parses [(Lone.bytes, Lone.tree)]) (pieces Lone.built) collect1 release1 reached1 walk1 Lone.src)
#eval IO.eprintln "Ref"
kernel% (KB.lifted.KB.stageA1 (parses [(Ref.bytes, Ref.tree)]) (pieces Ref.built) collect1 release1 reached1 walk1 Ref.src)
end KB
