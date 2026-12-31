import Fixtures.ProgramCallables
import Whitefoot.ConcurrencyProof.WaitCalls
import Whitefoot.Attempts
import Whitefoot.ReadProgram.Reader
import Fixtures.ParallelPaths
import Fixtures.SafetyControls

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ParallelLaws
open Kernel.SafetyControls (headersPass headersAccepted isAccept eq_accept)

def R (p : SourceProgram) := programReader p none 64

def record (r : Modules.FileId × RecordKind × Bytes) : Bool :=
  match judgeRecord r.2.1 r.2.2 with
  | .derived tree _ => canonical tree r.2.2 && (giveFailures tree).isEmpty
  | _ => false

def checksPass (a : Reader) (p : SourceProgram) : Bool :=
  letI := a.bodyTypes p
  let c := a.symbolic p
  let st := statesOf c (a.derives p)
  a.readable p && (a.invariantFailures p).isEmpty && p.binds && p.records.all record &&
    isAccept (Modules.check a.moduleParams (a.fuel p) a.select a.judgments a.instances a.suppliedDecl (a.modules p)) &&
    accepted (a.cells p) (a.answers p) (a.bodies p) &&
    ((a.functions p).all fun f => (fnCheck (a.functions p) (a.nodeStates p f.name) f).isNone) &&
    (incompleteFlow (a.params p) (a.source p) c st).isEmpty &&
    (missingCalls (a.params p) (a.stateParams p) (a.source p) c).isEmpty &&
    (unformedCalls c st).isEmpty && (unformedSteps c (a.derives p) st).isEmpty &&
    headersPass c (a.derives p) && (callRejections c (a.derives p)).isEmpty &&
    (stateRejections (a.stateParams p) (a.source p) c (a.derives p)).isEmpty &&
    (sourceRejections (a.params p) (a.source p) (a.typing p)).isEmpty &&
    (a.certified p).all fun l => ((a.judges p).certificate l).isNone

theorem accepts {a : Reader} {p : SourceProgram} (pass : checksPass a p = true) : a.Accepts p := by
  letI := a.bodyTypes p
  simp only [checksPass, Bool.and_eq_true, List.isEmpty_iff] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨read, invariants⟩, binds⟩, records⟩, mods⟩, own⟩, calls⟩, flow⟩, missing⟩,
    formed⟩, steps⟩, headers⟩, req⟩, states⟩, contexts⟩, certs⟩ := pass
  refine ⟨read, invariants, binds, ?_, eq_accept mods, own, ?_, ⟨flow, missing, formed, steps⟩,
    headersAccepted headers, req, states, contexts, ?_⟩
  · intro r h
    have hr := List.all_eq_true.mp records r h
    unfold record at hr
    split at hr
    · rename_i t ts eq
      exact ⟨t, ts, eq, (Bool.and_eq_true_iff.mp hr).1, List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hr).2⟩
    · contradiction
  · exact fun f h => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp calls f h)
  · exact fun l h => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp certs l h)

def bad := bundle "fn main() -> result: u64 pure {\n  return 1_u64 / 0_u64;\n}\n"
def invalid := bundle "fn main() -> result: unit pure { return unit; }\n"

#guard checksPass (R loneReturn) loneReturn
#guard checksPass (R pair) pair
#guard !(R emptyBody).readable emptyBody
#guard !checksPass (R invalid) invalid
#guard !checksPass (R bad) bad
#guard [echo,times,ParallelRuntime.flat,ParallelRuntime.inner].all fun p => (R p).readable p

def selected (fn : String) := programReader entries (some (.decl ⟨[], []⟩ fn)) 64

#guard [("first", 1), ("second", 2), ("third", 2)].all fun (fn, n) =>
  ((selected fn).source entries |>.fn? "main").any fun f => f.body.length == n
#guard !(selected "keep").readable entries

def invariantProgram (field clauses : String) := bundle ("struct Meter {\n  " ++ field ++
  "inner: u8;\n" ++ clauses ++ "}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")
def clause := "  invariant small(m): m.inner <= 9_u8;\n"
def formed := invariantProgram "" clause
def publicWrite := invariantProgram "public " clause
def duplicate := invariantProgram "" (clause ++ clause)
def constantOnly := invariantProgram "" "  invariant small(m): 0_u8 <= 9_u8;\n"
def wrongField := invariantProgram "" "  invariant small(m): m.absent <= 9_u8;\n"

#guard ((R formed).invariantFailures formed).isEmpty
#guard [publicWrite,duplicate,constantOnly,wrongField].all fun p =>
  !((R p).invariantFailures p).isEmpty

open ArrivalValues
local instance : DecidableEq Ty := Ty.decEq

def mapped (p : SourceProgram) (i j : Nat) :=
  let r := project (inputs p none 64) p
  let ps := r.calls.points
  (ps.sourcePoint i j).any fun pt => ps.code.nodeOf ps.bodies pt == some (i,j)

#guard !(mapped ParallelVariants.indexed 2 3)
def problems (p : SourceProgram) : List (Nat × Nat × String × Bool × Bool) := Id.run do
  let r := project (inputs p none 64) p
  let mut out := []
  for (b,i) in r.calls.points.bodies.prog.zipIdx do
    for j in [:b.nodes.length] do
      let some st := r.atNode i j | continue
      let captures := (r.calls.points.bodies.parts[i]?.bind Prod.snd).toList.flatMap fun part =>
        part.captures.map Prod.fst
      for k in (b.syms.map Prod.fst ++ captures).eraseDups do
        let q : Query Ty := .le k k
        if r.proves i j q then
          let origin := stateAnswers r.input r.heads r.calls.points.bodies.prog r.atNode i j q
          let asked := (q.toObligation b j st).isNone ||
            generated r.calls.cells (r.proves i) b j q
          if !origin || !asked then out := (i,j,reprStr k,origin,asked) :: out
  return out

#guard (problems ParallelVariants.indexed).contains (2,3,"Kernel.Sym.at 0",true,false)
#guard (problems ParallelPaths.constantIndex).contains (2,0,"Kernel.Sym.at 0",false,true)
#guard (problems ParallelPaths.same).contains (0,5,"Kernel.Sym.at 0",true,false)
#guard (problems ParallelVariants.indexed).contains (2,4,"Kernel.Sym.at 1",true,false)
#guard mapped ParallelVariants.indexed 2 4
#guard mapped ParallelPaths.constantIndex 2 0
#guard [ParallelPaths.constantIndex,ParallelPaths.same,formed].all fun p => checksPass (R p) p

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram ParallelLaws
local instance : DecidableEq Ty := Ty.decEq

def staticChecks (p : SourceProgram) : List Bool :=
  let r := project (inputs p none 64) p
  let tc := r.calls.cells
  let bs := r.calls.points.bodies.prog
  [programFormed tc r.proves bs, namesFormed bs, programPlacesNamed tc r.proves bs,
   readOnlyStatesKept tc r.proves bs, resultsReceived tc bs, programReleasesOwners tc r.proves bs,
   literalsWithoutHandles bs, CallsDeclareWaits r.code.base.params r.code.base.source] ++ testViews r

def released (p : SourceProgram) := Id.run do
  let r := project (inputs p none 64) p
  let ps := r.calls.points
  let mut out := []
  for ((_,part),i) in ps.bodies.parts.zipIdx do
    let some b := part | continue
    for j in [:b.body.nodes.length] do
      let some pt := ps.sourcePoint i j | continue
      let some (_,scopes) := b.leaving j | continue
      let gone := scopes.flatten
      let release := ps.code.base.params.release pt ([],0)
      if !(release gone).isEmpty && (release ("" :: gone)).isEmpty then
        out := (pt.fn,pt.pos,pt.phase,gone) :: out
  return out

#guard [loneReturn,pair,echo,times,ParallelVariants.indexed,ParallelRuntime.flat,ParallelRuntime.inner].all
  fun p => (staticChecks p).all id
#guard [echo,ParallelVariants.indexed].all fun p => checksPass (R p) p
#guard released pair == [("main",[2],0,["y@[1]", "x@[0]"])]

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def externals (p : SourceProgram) := Id.run do
  let a := programReader p (some (.decl ⟨[], []⟩ "run")) 64
  let mut out := []
  for f in a.functions p do
    if f.body.isSome then continue
    let some (sig,_,written) := a.declaration p f.name | continue
    let some d := (a.stateParams p).declared f.name | continue
    out := (f.name,sig.params.map (·.2.2),written.length,d.ctx.supplied) :: out
  return out

#guard (externals outside).map Prod.snd == [([true],1,true)]
#guard (externals supplies).map Prod.snd ==
  [([true,false],2,true),([true,false],2,true),([],0,true),([],0,true),([true],1,true)]

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def atomicSource (kind : String) := bundle ("fn main(cell: " ++ kind ++ ") -> result: unit pure waits {
  atomic value = &cell {
    let n = value^;
  }
  return unit;
}
")

def targetModes (kind : String) :=
  let p := atomicSource kind
  let g := inputs p none 64
  let b := builtOf g p
  let prm := rowInputs b (outerOf b) (selectedOf b)
  let pt : SourcePt := {fn := "main", pos := [0]}
  ((R p).readable p, prm.readOnlyTarget b.source pt 0, prm.settles b.source pt 0,
    prm.settles b.source pt 1)

#guard (targetModes "Shared<u64>").2 == (some false,some false,none)
#guard (targetModes "SharedRead<u64>").2 == (some true,some false,none)
#guard (targetModes "u64").2.2.1 == none
end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ArrivalValues ParallelLaws

theorem releaseConflict {prm : RowParams} {pt : SourcePt} {act : ActId}
    {x : String} {xs : List String} (one : (prm.release pt act xs).isEmpty = false)
    (more : (prm.release pt act (x :: xs)).isEmpty = true) : ¬ ReleasesEach prm := by
  intro law
  obtain ⟨walk, eq⟩ := law pt
  rw [eq] at one
  rw [eq, List.filterMap_cons] at more
  split at more
  · exact Bool.false_ne_true (one.symm.trans more)
  · contradiction

theorem originConflict {a : Reader} {p : SourceProgram} {node : SourcePt → Option (Nat × Nat)}
    {states : Nat → Nat → Option (State (a.setting p))} {heads : Nat → Nat → Option String}
    {i j : Nat} {q : Query a.BodyTy} (ordinary : q.isApart = false) (yes : a.answers p i j q = true)
    (no : prOfStates (a.derives p) heads (a.bodies p) states i j q = false) :
    ReaderSites a p node states heads → False :=
  fun sites => Bool.false_ne_true (no.symm.trans (sites.origin i j q ordinary yes))

theorem questionConflict {a : Reader} {p : SourceProgram} {i j : Nat} {st : State (a.setting p)}
    {b : Body a.BodyTy} {q : Query a.BodyTy} (get : (a.bodies p)[i]? = some b)
    (yes : a.answers p i j q = true) (read : (q.toObligation b j st).isSome = true)
    (unused : generated (a.cells p) (a.answers p i) b j q = false) :
    Questions (a.cells p) (a.bodies p) (a.answers p) i j st → False := by
  obtain ⟨o,h⟩ := Option.isSome_iff_exists.mp read
  exact fun qs => Bool.false_ne_true (unused.symm.trans (qs.listed b get q o yes h).1)

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def domain (p : SourceProgram) :=
  match readParallel (inputs p none 64) p with
  | .error es => reprStr (es.map ReadBodies.UnreadForm.form)
  | .ok r => reprStr (r.unread.map ReadRecords.Unread.form)

#guard [atomicSource "Shared<u64>",atomicSource "SharedRead<u64>",formed].map domain ==
  [reprStr [ReadBodies.Unread.untyped "the binding value"],
   reprStr [ReadBodies.Unread.untyped "the binding value"],"[]"]

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ParallelLaws

/-- Two named entries, and what the package holds beside its functions. -/
def graphWith (beside : String) := Modules.Fixtures.Forms.inputOf (.graph []) [[]]
    [(([], "modules.wfg"), "pkg: [];\n\nentry one = pkg::first;\n\nentry two = pkg::second;\n"),
     (([], "module.wfm"), "public fn first() -> result: unit pure doc \"One.\";\n\npublic fn second() -> result: unit pure doc \"Two.\";\n"),
     (([], "main.wf"),
      "fn first() -> result: unit pure {\n  return unit;\n}\n\nfn second() -> result: unit pure {\n  let x = 2_u8;\n  return unit;\n}\n\nfn third() -> result: unit pure {\n  return unit;\n}\n" ++ beside)]

def graphProgram := graphWith ""
-- No entry reaches an instance of this function.
def graphKeep := graphWith "\nfn keep<T: copy>(x: T) -> result: T pure {\n  return x;\n}\n"

def byName (p : SourceProgram) (fn : String) :=
  let r := programReader p (some (.decl ⟨[], []⟩ fn)) 64
  (r.readable p, checksPass r p, ((r.source p).fn? "main").map (·.body.length))

#guard ([bad,invalid,loneReturn].map (fun p => (domain p,(R p).readable p, checksPass (R p) p)),
  [graphProgram,graphKeep].map fun p => ["first","second","third"].map (byName p)) ==
    ([("[]", true, false), ("[]", true, false), ("[]", true, true)],
     List.replicate 2 [(true, true, some 1), (true, true, some 2), (true, true, some 1)])
end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def stepCounts (p : SourceProgram) : Bool :=
  let r := R p
  (r.certified p).all fun v => (r.source p).fns.any fun f =>
    (statementsOf f).any fun x =>
      ((r.stateParams p).separation f x.1).any fun c => !v.steps.isEmpty && v.steps.length == c.steps.length

#guard [true,false].all fun generic =>
  let p := ParallelVariants.fill generic
  !((R p).certified p).isEmpty && stepCounts p && !checksPass (R p) p

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ParallelPaths
def sample (p : SourceProgram) :=
  (checksPass (R p) p, ((staticChecks p).zipIdx.filter (!·.1)).map Prod.snd)
#guard [trip, middle, branch, afterReturn, same, swapped, mix, structArg, deep, repeated,
  constantIndex, boundIndex, ParallelVariants.owned, ParallelVariants.nested,
  ParallelExecution.fromMain true, ParallelExecution.fromMain false, formed].map sample ==
  [(true, []), (true, []), (true, []), (false, [22]), (true, []), (true, []), (true, []), (false, []), (false, []),
   (true, []), (true, []), (false, []), (false, []), (true, []), (true, []), (false, [22]), (true, [])]
end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def movePart := bundle "struct Pair {
  left: Box<u64>;
  right: Box<u64>;
}

fn main(pair: Pair) -> result: unit pure {
  let a = move pair.left;
  return unit;
}
"

def implicitDrop := bundle "fn main(a: Box<u64>) -> result: unit pure {
  return unit;
}
"

def lengthRead (moved : Bool) := bundle ("fn main(a: Array<Box<u64>, 2>) -> result: u64 pure {
" ++ (if moved then "  let b = move a;
" else "") ++ "  let n = a.len;
  return n;
}
")

def reference := bundle "fn main(a: &u64) -> result: u64 reads(a) {
  return a^;
}
"

def swaps (ty : String) := bundle ("fn main(a: " ++ ty ++ ", b: " ++ ty ++ ") -> result: unit pure {
  swap(first: &a, second: &b);
  return unit;
}
")

def signatureKinds (kind : String) := bundle ("fn main(a: &" ++ kind ++ ") -> result: unit reads(a) {
  return unit;
}
")

#guard ([movePart,implicitDrop,lengthRead false,lengthRead true,reference,swaps "u8",swaps "u64",
  signatureKinds "[u64]",signatureKinds "Run<u64>",signatureKinds "Entries<u64>"].map
    fun p => (domain p,sample p)) ==
  [("[]", true, []), ("[]", true, []), ("[]", true, []), ("[]", false, [21]), ("[]", true, []), ("[]", true, []),
   ("[]", true, []), ("[]", false, [22]), ("[]", false, [22]), ("[]", false, [22])]

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
open Kernel.SafetyControls (isAccept)

def frontChecks (p : SourceProgram) :=
  let a := programReader p (some (.decl ⟨[], []⟩ "first")) 64
  (p.binds,p.records.map record,
    isAccept (Modules.check a.moduleParams (a.fuel p) a.select a.judgments a.instances a.suppliedDecl (a.modules p)))
-- Probe the front end separately from the chapter checks.
#guard [graphProgram,entries].map frontChecks ==
  [(true,[true,true,true],true),(true,[false,true,true],true)]
end ProgramReader
