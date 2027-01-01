import Whitefoot.ReadProgram.ParallelLaws
import Whitefoot.ReadProgram.Parallel.Defs
import Whitefoot.SafetyProof.MemberActions
import Fixtures.SharedOffsets
import Fixtures.ProgramSource

/-! Parallel reading of numbered members, actions and certificates. -/

namespace Kernel.ParallelTests
open SharedOffsets

private def absent : Member SitePlace := { accesses := [], mayWait := true }

#guard (judgesOf secondCaseParams (program "lo") []).obligations absent == .proved
#guard (judgesOf secondCaseParams (program "lo") [(absent, false)]).obligations absent == .unproved

#guard (loop.members secondCaseParams (program "lo")).any fun ms =>
  ms.length == 1 && (loop.view (program "lo") (ms.map Prod.fst)).any fun v =>
    v.member 0 == v.member 1 && ms.head?.any fun x => x.1 == v.member 1 && x.2

/-- The old lookup and enumeration disagree even for a prelude type. -/
private def oldSetting (src : Source) : StateSetting :=
  let d := SiteTypes.read src
  { secondCaseStateSetting with
    listedLayout := fun _ => none
    toRelSetting := d.base
    partSteps := if d.signatures.isEmpty then fun _ => [] else d.cellsOf.partSteps }

-- A payload lookup must also occur among the steps to the type's parts.
example {src : Source} (empty : (SiteTypes.read src).signatures.isEmpty = true) :
    ¬ StateLaws (oldSetting src) := by
  intro laws
  let t := MT.owned (.named (.prelude "Result") [Ty.u64, Ty.u64] [] [])
  have mem := laws.steps_payloads t "Ok" "value" 0 (.owned Ty.u64) rfl
  change (SStep.payload "Ok" "value", MT.owned Ty.u64) ∈
    (if (SiteTypes.read src).signatures.isEmpty then fun _ => [] else
      (SiteTypes.read src).cellsOf.partSteps) t at mem
  rw [empty, ite_eq_left rfl] at mem
  exact List.not_mem_nil mem

#guard (SiteTypes.read (program "lo")).signatures.isEmpty

private def payloadOK (s : StateSetting) (t u : s.Ty) : Bool :=
  (s.payloadField t "Ok" "value").any fun (_, ty) =>
    s.sameTy ty u && (s.partSteps t).any fun (step, value) =>
      step == .payload "Ok" "value" && s.sameTy value u

private def result := MT.owned (.named (.prelude "Result") [Ty.u64, Ty.u64] [] [])
#guard !payloadOK (oldSetting (program "lo")) result (.owned Ty.u64)
#guard payloadOK (siteStateSetting (program "lo")) result (.owned Ty.u64)

end Kernel.ParallelTests

namespace Kernel.ReadProgram.Fixtures
private def withLoop (name extra : String) := "fn " ++ name ++ "() -> result: unit pure {\n" ++ extra ++
  "  for (\n    i in 0_u64..2_u64,\n    apart(a, b) {\n    }\n  ) {\n    let x = i;\n  }\n  return unit;\n}\n"

private def spare := bundle (withLoop "spare<T>" "" ++ "\nfn main() -> result: unit pure {\n  return unit;\n}\n")
private def localFact := bundle (withLoop "main" "  invariant low: 0_u64 <= 1_u64;\n")
private def directLoop := bundle (withLoop "main" "")

#guard (allApart given spare).map (·.generic.map (·.name)) == [some "spare"]
#guard (allApart given directLoop).map (·.origin.bind Prod.fst |>.isSome) == [true]
#guard (allApart given localFact).map (fun a => hasInvariant a.loop.f) == [true]
#guard (certificates given localFact secondCaseParams).entries.isEmpty &&
  (certificates given localFact secondCaseParams).unread.length == 1
#guard (allApart given uncalled).isEmpty
open CallPlaces
private def boundary : Boundary Ty Unit :=
  ⟨[⟨"r", .ref, Ty.u64⟩, ⟨"v", .owned, Ty.u64⟩], [], [{ cat := .writes, root := "r", steps := [] }],
    false, [], [], false, false⟩
private def place (x : String) : CodePath := ⟨.binding x, []⟩
private def applied : CallSite :=
  { callee := "put", args := [.ref [place "a"], .byValue false (some (place "b")) [place "i", place "i"] "saved"]
    selectors := [(0, place "keys")] }

#guard (List.range applied.args.length).all (agrees boundary applied.args)
#guard !(agrees boundary [.ref [], .byValue true (some ⟨.binding "a", [.below 0 "r"]⟩) [] "v"] 1)
#guard (callPart 8 boundary applied (fun _ _ => (none : Option (Located CodePath)))).map
  (fun a => (a.argument, a.foot.place.isNone)) ==
    [(some 0,true), (some 1,true), (some 1,true), (some 1,true), (some 0,true)]
#guard (callPart 8 boundary applied (fun i p => some { place := p, cell := some i, forwarded := true })).head?.any
  (fun a => a.foot.use == .callWrite 0 "put" "r")

private def valueTransfer : Bool :=
  let ty := MT.owned Ty.u64
  let dc : DeclaredCall secondCaseStateSetting :=
    { callee := "copy", way := .body, args := [("v", .node "atom" [])]
      decl := { params := ["v"], resultTy := ty, contract := ⟨["v"], "out", [], []⟩
                ctx := { params := [("v", ty)] } } }
  (callInfoBy (fun x _ => some ([.read x "a" []], x)) dc id "out" "call").any fun (acts, info) =>
    acts.length == 1 && info.values == [("v", "argument v")] && info.valueAccesses.isEmpty

#guard valueTransfer

private def runPair := bundle
  "fn main() -> result: unit pure {\n  let x = 1_u64;\n  let y = 2_u64;\n  return unit;\n}\n"

private def summary (src : SourceProgram) : List String × List (SPos × Nat × SiteForm) × Nat × List (Option Nat) := match readParallel given src with
  | .error us => (us.map (fun u => reprStr u.form), [], 0, [])
  | .ok r => (r.unread.map (fun u => reprStr u.form),
      r.code.sites.map (fun s => (s.first,s.count,s.form)),
      r.certified.length,
      r.code.sites.map fun s => (r.accesses s 0).map List.length)

#guard summary directLoop == ([], [([0], 1, .certified)], 1, [some 1])
#guard summary runPair == ([], [([0], 2, .run)], 0, [some 0])
#guard summary spare == ([reprStr ReadRecords.Form.unreadClause], [], 0, [])
#guard summary localFact == ([reprStr ReadRecords.Form.unreadClause], [([1], 1, .certified)], 0, [some 1])

example {src : Source} (s : src.structs = []) (e : src.enums = []) (l : src.linked = []) :
    StateLaws (siteStateSetting src) :=
  siteStateLaws (siteInput_lawful s e l)


private def byValue := bundle
  "fn echo(x: u64) -> result: u64 pure {\n  return x;\n}\n\nfn main() -> result: unit pure {\n  let a = 1_u64;\n  let b = echo(x: a);\n  let c = echo(x: a);\n  return unit;\n}\n"

private def shifted := bundle ((withLoop "main" "").replace "0_u64..2_u64" "4_u64..7_u64")

private def perMember (src : SourceProgram) : Option (List (List (List (Option Nat × Bool)))) := do
  let r ← (readParallel given src).toOption
  guard r.unread.isEmpty
  r.code.sites.mapM fun s => (List.range s.solo.length).mapM fun k => do
    return (← r.accesses s k).map fun a => (a.argument, a.foot.place.isSome)

#guard perMember byValue == some [[[(some 0,true)],[(some 0,true)]]]
#guard perMember shifted == some [[[(none,true)]]]
#guard (readParallel given twice).toOption.any fun r =>
  r.unread.isEmpty && r.code.sites.any fun s => s.count == 2 && (r.accesses s 1).isSome
#guard (readParallel given directLoop).toOption.any fun r => r.answers == some [none]
#guard (readParallel given spare).toOption.any fun r => r.answers.isNone
#guard (readParallel given localFact).toOption.any fun r => r.answers.isNone

open CallPlaces

example {σ : StateSetting} (info : CallInfo σ) (empty : info.valueAccesses = [])
    (code : SourcePlace → CodePath) (values : Nat → Option Operand) :
    ¬ Evaluated boundary info applied.args code values := by
  intro h
  have eq := valueAccesses_eq h
  rw [empty, List.map_nil] at eq
  have ne : (byValueEffects applied.args).isEmpty = false := rfl
  rw [← eq] at ne
  cases ne

private def pairs (src : SourceProgram) := (readParallel given src).toOption.map fun r =>
  (MemberEntry.table r.code).map fun (m,_) => m.accesses.map fun (a : FootAccess SitePlace) =>
    (a.use, a.place.map fun (q : SitePlace) => (q.here, q.place.root))
private def roots (src : SourceProgram) : Option (List (List (List (Nat × Option SRoot)))) := do
  let r ← (readParallel given src).toOption
  r.code.sites.mapM fun s => (List.range s.solo.length).mapM fun k => do
    return (← r.accesses s k).map fun a => (a.node, a.foot.place.map Loc.root)
#guard roots byValue == some [[[(2,some (.binding "a@[0]"))],[(3,some (.binding "a@[0]"))]]]
#guard roots directLoop == some [[[(3,some (.binding "i@[0, 0]"))]]]
#guard pairs byValue == some [[(.write,some ([1],.binding "b@[1]")), (.read,some ([1],.binding "a@[0]"))],
  [(.write,some ([2],.binding "c@[2]")), (.read,some ([2],.binding "a@[0]"))]]
private def counted (src : SourceProgram) := (readParallel given src).toOption.any fun r =>
  r.code.sites.all fun s => (r.code.base.source.fn? s.fn).any fun f =>
    s.solo.all fun m => accountsFor r.calls (MemberEntry.context r.code s f m)
#guard [byValue, directLoop, shifted, twice, runPair].all counted

private def aRead := accessKey (some ([0], .binding "x")) .read
#guard account [aRead, aRead] [aRead, aRead]
#guard !account [aRead, aRead] [aRead]
#guard !account [accessKey none .read] [aRead]
#guard !account [accessKey none (.callWrite 0 "put" "x")] [accessKey none (.markWrite 0 "" false)]
private def headerFact := bundle ((withLoop "main" "").replace
  "    apart(a, b)" "    invariant low: i <= 2_u64,\n    apart(a, b)")
#guard (allApart given headerFact).map (fun a => hasInvariant a.loop.f) == [true]
#guard (certificates given headerFact secondCaseParams).unread.length == 1

private def sameMeasures (src : SourceProgram) : Bool :=
  (readParallel given src).toOption.any fun r =>
    let site := siteStateSetting r.code.base.source
    let prog := r.input.chapterSetting
    let w := Owned.int 64 false 1
    [MT.owned Ty.u64, .owned (.run false Ty.u64), .owned (.run true Ty.u64),
      .owned (.named (.prelude "Segments") [Ty.u64] [] [])].all fun ty =>
        site.measurePath ty w "len" == prog.measurePath ty w "len" &&
          site.selectsElement ty == prog.selectsElement ty
#guard sameMeasures twice

private def callsOf {σ : StateSetting} (c : SrcCode σ) :=
  c.table.filterMap fun (q, t) => match t with
    | .continuation p acts info _ => some (p.pos, p.phase, q.tag, acts.length, info.callee, info.values)
    | _ => none

private def memberCalls (src : SourceProgram) := do
  let r ← (readParallel given src).toOption
  let s ← r.code.sites.head?
  let f ← r.code.base.source.fn? s.fn
  let m ← s.solo.head?
  let c := soloCode r.code.base.params r.code.base.source f (s.outer ++ [m])
  return (callsOf c, callsOf (r.independent s m))

#guard [byValue, twice].all fun src => (memberCalls src).any fun (a,b) => a == b && a.length == 2
private def matched (src : SourceProgram) := (readParallel given src).toOption.any fun r =>
  r.code.sites.all fun s => (r.code.base.source.fn? s.fn).any fun f =>
    s.solo.all fun m =>
      let a := memberTransfers encodedMT s.fn m (r.independent s m)
      let b := memberTransfers id s.fn m (soloCode r.code.base.params r.code.base.source f (s.outer ++ [m]))
      !a.isEmpty && a == b
#guard [twice, byValue, shifted, directLoop, runPair].all matched
private def mul (a b : String) := Action.row "z" "mul" [a,b] (.owned Ty.u64)
#guard mul "x" "y" != mul "y" "x"
#guard mul "x" "y" != .row "z" "mul" ["x","y"] (.owned (.int 32 false))
private def mulPair := bundle
  "fn main() -> result: unit pure {\n  let a = 1_u64;\n  let b = 2_u64;\n  let x = a * b;\n  let y = b * a;\n  return unit;\n}\n"

private def nested := bundle
  "fn main() -> result: unit pure {\n  for (\n    i in 2_u64..4_u64\n  ) {\n    let x = i;\n    let y = i;\n  }\n  return unit;\n}\n"

#guard summary mulPair == ([], [([0], 2, .run), ([2], 2, .run)], 0, [some 0, some 2])
#guard summary nested == ([], [([0], 1, .loop), ([0,0,0], 2, .run)], 0, [some 2, some 1])
#guard matched mulPair && matched nested
#guard (programSites (builtOf given nested) (outerOf (builtOf given nested))).any
  (fun s => s.outer == [.iteration [0]])
end Kernel.ReadProgram.Fixtures
