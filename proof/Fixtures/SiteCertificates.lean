import Fixtures.DerivedSites
import Whitefoot.SiteViewsFormed
import Whitefoot.SoloStarts
import Whitefoot.SoloTable

/-! # The certificates of whole programs

Each program holds one loop with a separation certificate. Its verdict
(`CertifiedAt.verdict`) is compared with the one listed: that it holds, the rule
a rejection cites and under [PAR-3] the two accesses it names, or none where
this reading does not form what [PAR-3] judges. "Left out" is listed where it
forms all of that and withholds the verdict for what it leaves out
(`onlyLeftOut`). A holding certificate makes its loop a site unless another of
[PAR-1]'s conditions refuses it, an obligation of the iteration that rests on what
an earlier one establishes among them. An entry marked #2150 or #2207 is a limit
of the model: the draft judges its certificate, and this reading gives no verdict.
`SiteComparisons.lean` lists those whose verdict rests on the branches taken.

`rowSites_separate` is the race statement's part on what the judges separate,
of the program whose pair only its step separates. Of its conditions this
program leaves three: that the derivation's answers are true, that what the row
keeps apart is apart, and that references are well formed. -/

namespace SiteCertificates

open Kernel
open DerivedSites (params)

/-- The caller only supplies family bounds before evaluating the arguments. -/
example {src : Source} {prm : RowParams} {st : SiteState src}
    {before : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
    (edges : DescribeProof.CallEdges.Given (siteStateParams src prm) before info)
    (published : QuotientProof.Published st.facts) :
    QuotientProof.Published (siteActs st before).facts :=
  SiteWithdrawal.published_arguments (st := st) edges published

/-- Even after withholding inside nested members, a start cannot introduce
a new row or change a row's condition or route while evaluating arguments. -/
example (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember)
    (w : Withheld) (p : SPt) (st : SiteState src)
    {before : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
    (start : (p, before, info) ∈ (withheldCode prm src f path w).starts)
    (g : Fact) (mem : g ∈ (siteActs st before).facts) (row : g.source = .row) :
    g ∈ st.facts :=
  SiteWithdrawal.start_rows prm src f path w p st start g mem row

/-- A family recognized after argument evaluation matches a FirstRow
in the withheld table with the same clause and binder. The transfer
witness need not belong to the start's dependency path. -/
example (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember)
    (w : Withheld) (p : SPt) (st : SiteState src)
    {before : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
    (g : Fact) (c : RangeClause) (x : String) (q : Term) :
    let code := withheldCode prm src f path w
    (p, before, info) ∈ code.starts →
    (siteStatesOf code (siteDerivationFor src code)).lookup p = some st →
    g ∈ (siteActs st before).facts → rowFamily g = some (c, x, q) →
    ∃ original : Fact, ∃ extra : Cond,
      QuotientProof.FirstRow code (siteDerivationFor src code) original ∧
      g = { original with cond := extra ++ original.cond } ∧
      rowFamily original = some (c, x, q) := by
  intro code start lookup mem family
  exact QuotientProof.family_origin code _ lookup
    (SiteWithdrawal.start_rows prm src f path w p st start) mem family

/-- The structural path ends at this lookup, including when the table
visits a point repeatedly. It makes no claim about the active arm. -/
example (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember)
    (w : Withheld) (p : SPt) (st : SiteState src)
    {before : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
    (g : Fact) (c : RangeClause) (x : String) (q : Term) :
    let code := withheldCode prm src f path w
    (p, before, info) ∈ code.starts →
    (siteStatesOf code (siteDerivationFor src code)).lookup p = some st →
    g ∈ (siteActs st before).facts → rowFamily g = some (c, x, q) →
    ∃ original : Fact, ∃ extra : Cond,
      QuotientProof.RowPath code (siteDerivationFor src code) code.order p st g original extra ∧
      rowFamily original = some (c, x, q) := by
  intro code start lookup mem family
  exact QuotientProof.family_path code _ lookup
    (SiteWithdrawal.start_rows prm src f path w p st start) mem family

/-- The name of a value written at once is the name with its tag apart. -/
private theorem value_name (a : String) : a ++ toString " value" = a ++ toString " " ++ toString "value" := by
  have parts : toString " value" = toString " " ++ toString "value" := by
    first | rfl | decide +kernel | simp
  rw [String.append_assoc, parts]

/-- An infix result follows both operand walks. Its generated name and
the final row's formation need no independent premises. -/
example (prm : RowParams) (src : Source) (pt : SourcePt) (rd : ActReads (siteStateSetting src))
    (fuel : Nat) (e a op b : Tree) (st : SiteState src)
    (acts : List (Act (siteStateSetting src))) (x : String)
    (kids : e.kids = [a, .node "infix_tail" [op, b]])
    (slash : String.join (op.tokens.map (·.text)) = "/")
    (made : exprActs prm (siteStateParams src prm) src rd (siteStateSetting src).truth fuel
      s!"{pt.pos}.{pt.phase} value" e = some (acts, x))
    (laws : StateLaws (siteStateSetting src)) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true)
    (free : st.has "%quotient bound" = false)
    (prior : QuotientProof.Published st.facts) :
    QuotientProof.Published (siteActs st acts).facts := by
  rw [value_name] at made
  refine SiteWithdrawal.published_infix prm src pt "value" rd fuel e a op b st acts x
    kids ?_ made laws wf formed free prior
  rw [slash]
  exact List.mem_cons_self

/-- A shift may publish a nested division. The source client supplies
neither a decoded row key nor the number or names of its operands. -/
example (prm : RowParams) (src : Source) (pt : SourcePt) (rd : ActReads (siteStateSetting src))
    (fuel : Nat) (e : Tree) (ck : List Tree) (st : SiteState src)
    (acts : List (Act (siteStateSetting src))) (x : String)
    (kids : e.kids = [.node "call" ck])
    (target : resolveCall prm src (.node "call" ck) = .operation "ishr")
    (made : exprActs prm (siteStateParams src prm) src rd (siteStateSetting src).truth fuel
      s!"{pt.pos}.{pt.phase} value" e = some (acts, x))
    (laws : StateLaws (siteStateSetting src)) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true)
    (free : st.has "%quotient bound" = false)
    (prior : QuotientProof.Published st.facts) :
    QuotientProof.Published (siteActs st acts).facts := by
  rw [value_name] at made
  exact SiteWithdrawal.published_shift prm src pt "value" rd fuel e ck st acts x
    kids target made laws wf formed free prior

/-- `fill` writes elements of an array from a loop with the steps `steps` in
its certificate. The lines `first` stand before the loop, `clause` is one more
line of the contract, `header` are the invariants the loop's header states before
its certificate, `second` adds a parameter `b` that the row reads, and `range` is
the end of the loop's range. `of` names the type of `a`. The lines `last` follow the loop. -/
def fill (steps body : List String) (before after first clause header : List String := []) (second : Bool := false)
    (range : String := "count") (last : List String := []) (of : String := "&Array<u64, 64>") : Source :=
  readSource (.node "program" (judgedItems (linesBytes (before ++ [
    "fn fill(a: " ++ of ++ ", " ++ (if second then "b: &Array<u64, 64>, " else "") ++
      "words: u64, count: u64) -> result: unit " ++ (if second then "reads(b), " else "") ++ "writes(a) contract {",
    "  requires 1_u64 <= words;",
    "  requires words <= 65536_u64;",
    "  requires count <= 4294967296_u64;"] ++ clause ++ [
    "} {"] ++ first ++ [
    "  for (",
    s!"    i in 0_u64..{range},"] ++ header.map ("    invariant " ++ · ++ ",") ++ [
    "    apart(p, q) {"] ++ steps.map ("      " ++ ·) ++ [
    "    }",
    "  ) {"] ++ body.map ("    " ++ ·) ++ [
    "  }"] ++ last ++ [
    "  return unit;",
    "}"] ++ after))))

def row : List String := ["use words times (p + 1_u64 <= q);"]
def guarded (x : String) (r : String := "a") : List String :=
  ["if " ++ x ++ " < 64_u64 {", "  set " ++ r ++ "^[" ++ x ++ "] = i;", "}"]
/-- `r` leads to an array that is no parameter's. -/
def outer : List String := ["  let c = array_filled::<u64, 64>(value: 0_u64);", "  let r = &c;"]
/-- `r` leads to the run of all its elements. -/
def run : List String := ["  let c = array_filled::<u64, 64>(value: 0_u64);", "  let r = &c[0_u64..64_u64];"]

def beside : List String := outer ++ ["  let d = array_filled::<u64, 64>(value: 0_u64);"]

/-- Either branch can reach the loop with two iterations. -/
def either : List String := beside ++ ["  if words == 2_u64 {", "    set r = &d;", "  }"]

/-- Only when `r` leads to `d` does iteration 0 read what iteration 1 writes. -/
def readsSecond (first : List String) : Source :=
  fill [] ["let seen = d[1_u64];", "set r^[i] = i;"] (first := first) (range := "2_u64")

/-- A certified loop over three elements with the line `body`, in a loop whose
rounds after the first have `r` lead to elements of a part of `c` and not of
`c`: two shapes. -/
def unlike (body : String) (next : String := "&w^[1_u64..5_u64]") : Source :=
  readSource (.node "program" (judgedItems (linesBytes ([
    "fn fill(count: u64) -> result: unit pure {"] ++ outer.take 1 ++ [
    "  let w = &c[0_u64..6_u64];",
    "  let r = &c[0_u64..4_u64];",
    "  for (j in 0_u64..2_u64) {",
    "    if 3_u64 <= r^.len {",
    "      for (",
    "        i in 0_u64..3_u64,",
    "        apart(p, q) {",
    "        }",
    "      ) {",
    "        " ++ body,
    "      }",
    "    }",
    "    set r = " ++ next ++ ";",
    "  }",
    "  return unit;",
    "}"]))))

/-- Each outer iteration declares its own reference. Its inner loop changes
the selected range, and the two iterations can reach the same element. -/
def localRange (access : String) : Source :=
  fill [] ["let r = &c[0_u64..4_u64];", "for (k in 0_u64..2_u64) {",
    "  if i < r^.len {", "    " ++ access, "  }", "  set r = &c[1_u64..5_u64];", "}"]
    (first := outer.take 1) (range := "2_u64")

/-- Only the second root can collide with the direct write. The copy still
selects the range from the beginning of this inner iteration. -/
def localRoots (next : String) : Source :=
  fill [] (DerivedSites.localReads next ++ ["set d[i] = i;"])
    (first := [DerivedSites.array "c" 6, DerivedSites.array "d" 6]) (range := "2_u64")

#guard (DerivedSites.derived (DerivedSites.localLoop "c")).contains ([2], 1, .loop)
#guard !(DerivedSites.derived (DerivedSites.localLoop "d")).contains ([2], 1, .loop)

/-- The first slice has an opaque start at the inner header. Both slices
and the final element must still address the same kind of storage. -/
def slicedHeader (ty : String) (kind : RangeKind) : Bool := Id.run do
  let src := DerivedSites.pourRuns "reads(a)" [("a", ty)] (DerivedSites.times 2 [
    "    let r = &a^[0_u64..2_u64];", "    for (k in 0_u64..2_u64) {",
    "      if 1_u64 <= r^.len {", "        let q = &r^[0_u64..1_u64];",
    "        let x = q^[0_u64];", "      }", "      set r = &a^[1_u64..3_u64];", "    }"])
  let some f := src.fn? "pour" | return false
  let ctx := MemberCtx.of params src f [] (.iteration [0])
  return ctx.accesses.any fun a => a.place.any fun p =>
    match p.place.steps with
    | [.range x .., .range y .., .index z _] =>
      [x, y, z].all (fun cell => siteCells.rangeKind cell == some kind) && p.offsets.any p.localOffset
    | _ => false

#guard slicedHeader "&Run<u64>" .run
#guard slicedHeader "&[u64]" .contiguous

/-- The same private holder has two shapes. Neither the header's target
nor its endpoints can be shared across the outer iterations. -/
def localCover (access : String) : Source :=
  fill [] ["let r = &c[0_u64..4_u64];", "for (k in 0_u64..2_u64) {",
    "  if i < r^.len {", "    " ++ access, "  }", "  set r = &w^[1_u64..5_u64];", "}"]
    (first := outer.take 1 ++ ["  let w = &c[0_u64..6_u64];"]) (range := "2_u64")

/-- The inner range repeats both endpoints of the outer range. -/
def nestedRun (index : String) : Source :=
  fill [] [s!"set s^[{index}] = i;"] (first := run ++ ["  let s = &r^[0_u64..64_u64];"]) (range := "2_u64")

/-- An access as the source writes it: whether it writes, the binding it goes
to and what it indexes that by. -/
def accessText (a : FootAccess SitePlace) : String :=
  let named := fun (x : String) => ((x.splitOn "@").head?).getD x
  let place := match a.place with
    | none => "no place"
    | some p =>
      let root := match p.place.root with
        | .binding x | .refParam x | .constant x | .state x => named x
      let offsets := p.offsets.map fun
        | .lit n => toString n
        | .value x _ | .captured x .. => named x
        | .header _ x _ n => s!"{named x} {n}"
      root ++ String.join (offsets.map fun o => "[" ++ o ++ "]")
  (if a.use.writes then "write " else "read ") ++ place

/-- The two accesses a [PAR-3] rejection names, the lower iteration's first. -/
def pairNamed (src : Source) (l : CertifiedAt) (r : PermissionRejection) : List String :=
  let accesses := ((l.view params src).map (·.iteration.accesses)).getD []
  accesses.zipIdx.flatMap fun (a, i) => accesses.zipIdx.filterMap fun (b, j) =>
    if r.payload == s!"the accesses {i} and {j} of two iterations are left overlapping: unproved" then
      some (accessText a ++ ", " ++ accessText b)
    else none

/-- Whether everything a verdict needs is formed, and it is withheld only for
what the reading leaves out (`CertifiedAt.leavesOut`). -/
def onlyLeftOut (src : Source) (l : CertifiedAt) : Bool :=
  let l := l.alone params src
  match l.view params src, l.judge params src with
  | some v, some _ => v.iteration.accesses.all (·.place.isSome) && (l.unfollowed params src).isEmpty &&
      l.leavesOut params src v
  | _, _ => false

/-- The lines `body` in a loop whose own invariant says that the binder is below
ten, and which goes on past the tenth iteration only by its end. The iterations
before say so, and one by itself does not derive it. -/
def belowTen (body : List String) : Source :=
  fill [] (body ++ ["if i == 9_u64 {", "  loop {", "  }", "}"]) (before := limited) (header := ["ten: i <= 9_u64"])
where
  limited := ["fn limited(k: u64) -> result: unit pure contract {", "  requires k <= 9_u64;", "  ensures k <= 9_u64;",
    "} {", "  return unit;", "}"]

/-- The binder's element written, and the tenth after the first ten read. -/
def tenth : List String := guarded "i" ++ ["let seen = a^[10_u64];"]

/-- A range requirement that places the binder, and the lines of a loop that reads
the element after all it places. -/
def small : List String := ["  requires forall small(k in 0_u64..count): k < words;"]
def limit (steps : List String) (before after : List String := []) : Source :=
  fill steps (guarded "i" ++ ["if words < 64_u64 {", "  let seen = a^[words];", "}"]) before after (clause := small)

def bounds : List String := [
  "struct Bounds {",
  "  limit: u64;",
  "  invariant (b): forall small(k in 0_u64..4_u64): k < b.limit;",
  "}"]

/-- At the higher iteration the instance gives `q < b.limit`, hence both
writes miss the read at `mark`. No subscript of the invariant selects `q`.
A return in the body bars overlap independently of the access judgment. -/
def typedLimit (steps : List String) (extra : List String := []) (params : String := "")
    (first clause : List String := []) (leave : Bool := false) (readMark : Bool := true)
    (receiver : String := "b") (owner : String := "Bounds") (inside : List String := []) : Source :=
  readSource (.node "program" (judgedItems (linesBytes (bounds ++ extra ++ [
    "fn fill(a: &Array<u64, 8>, b: " ++ owner ++ ", mark: u64" ++ params ++ ") -> result: unit writes(a) contract {",
    "  requires " ++ receiver ++ ".limit == mark;"] ++ clause ++ [
    "} {"] ++ first ++ [
    "  for (",
    "    i in 0_u64..4_u64,",
    "    apart(p, q) {"] ++ steps.map ("      " ++ ·) ++ [
    "    }",
    "  ) {",
    "    set a^[i] = i;"] ++ inside ++
    (if readMark then ["    if mark < 8_u64 {", "      let seen = a^[mark];", "    }"] else []) ++
    (if leave then ["    if i == 2_u64 {", "      return unit;", "    }"] else []) ++ [
    "  }",
    "  return unit;",
    "}"]))))

def byType : String := "use small(b, q);"

/-- A late premise bounds the mark only when its own element exists.
Supply the earlier subscript reads at the measure input of the goal.
Only the last premise needs a schema in the derivation. -/
def lateLength (earlier : Nat) (index : Int) : Bool :=
  let word := Ty.int 64 false
  let st : State secondCaseStateSetting := {}
  let st := st.addValue "a" .own (.owned (arrayTy word 256))
  let st := st.addValue "b" .own (.owned (arrayTy word 2))
  let st := st.addValue "mark" .own (.owned word)
  let read := fun x i => Term.index (.name x) (.lit 64 false i)
  let bound := Rel.cmp .lt (.lit 64 false 3) (.name "mark")
  let prior := (List.range earlier).map fun i => read "a" (Int.ofNat i)
  let t := read "b" index
  let last := Stated.range { name := "last", binders := [], guards := [.paired t t], concl := [bound] }
  open ObligationProblem in
  let facts := st.facts ++ [premise last]
  let goal := Stated.rel bound
  let env := envOf st ["a", "b", "mark"] [] facts [] false goal
  let env := { env with premiseMeasures := neededMeasures prior ++ env.premiseMeasures }
  let env := env.fill facts [] false goal
  match goalTr env false goal with
  | .ok (g, more) => proves (env.problem facts [] goal g more)
  | .error _ => false

#guard lateLength 0 1
#guard lateLength 256 1
#guard !lateLength 256 2

def boxLimit (steps : List String) (first : List String := []) (leave : Bool := false) : Source :=
  typedLimit steps ["struct Holder {", "  inner: Bounds;", "  other: u64;", "}"]
    (first := first) (receiver := "b.inner") (owner := "Holder") (leave := leave)

/-- The same written step over a concrete type that admits the comparison or
one that does not. The containing function is never generic. -/
def orderedLimit (steps : List String) (ty : String := "Bool") (leave : Bool := false)
    (readMark : Bool := true) (first : List String := []) : Source :=
  typedLimit steps ["struct Pair<T> {", "  first: T;", "  second: T;",
    "  invariant ordered(pair): pair.first <= pair.second;", "}"]
    (", pair: Pair<" ++ ty ++ ">") first (leave := leave) (readMark := readMark)

def byOrder : String := "use ordered(pair);"

/-- A call whose return type alone bounds the field. Where its argument is
zero the requirement is immediate but gives no bound on `i`. Where it is
`i`, only the loop's own header would establish the requirement. -/
def callLimit (proved : Bool) : Source :=
  let arg := if proved then "0_u64" else "i"
  let stop := if proved then [] else ["if i == 9_u64 {", "  loop {", "  }", "}"]
  fill [] (["let b = limited(k: " ++ arg ++ ");", "if i <= b.limit {",
    "  if i < 64_u64 {", "    set a^[i] = i;", "  }", "}", "let seen = a^[10_u64];"] ++ stop)
    (before := ["struct Limited {", "  limit: u64;", "  invariant low(b): b.limit < 10_u64;", "}",
      "fn limited(k: u64) -> result: Limited pure contract {", "  requires k <= 9_u64;", "} {",
      "  return Limited(limit: k);", "}"])
    (header := if proved then [] else ["ten: i <= 9_u64"])

/-- Two reads of the same offset straddle a write of the receiver. The
pairs are inspected individually since the write itself also conflicts. -/
def acrossWrite : Source :=
  typedLimit [byType] (inside := ["    if mark < 8_u64 {", "      let prior = a^[mark];", "    }",
    "    set b.limit = 0_u64;"])

def retainsLaunch (src : Source) : Option Bool := do
  let l ← (certifiedOf src).head?
  let l := l.alone secondCaseParams src
  let v ← l.view secondCaseParams src
  let places := fun name => v.iteration.accesses.filterMap fun a =>
    if accessText a == name then a.place else none
  let p ← (places "write a[i]").head?
  let qs := places "read a[mark]"
  let key := l.pair.key false
  let table := readTable secondCaseParams src (key :: viewKeys [v.iteration])
  let R := table.look secondCaseParams src
  let r ← R key
  let st ← l.stateWith secondCaseParams src r
  let [h] ← r.captured.get | none
  return h.present st && qs.length == 2 &&
    qs.all fun q => (pairMerged R true p q).any fun m => h.present m.state

#eval show IO Unit from do
  unless retainsLaunch acrossWrite == some true do
    throw <| IO.userError "both access pairs must retain the range captured at launch"

/-- A refused call still writes through the reference it received. Its
explicit postcondition and the referent's type postcondition both go. -/
def writeThrough : Source :=
  typedLimit [byType] [
    "fn reset(x: &Bounds, k: u64) -> result: unit writes(x) contract {",
    "  requires k == 0_u64;", "  ensures x^.limit == 4_u64;", "} {",
    "  set x^.limit = 4_u64;", "  return unit;", "}"]
    (inside := ["    let tmp = b;", "    reset(x: &tmp, k: i);"])

def withheldWrite (src : Source) : Option Bool := do
  let l ← (certifiedOf src).head?
  let c := soloCode secondCaseParams src l.f l.path
  let w := (l.alone secondCaseParams src).withheld
  let (pt, _, original) ← c.continuations.find? (·.2.2.callee == "reset")
  let code := c.withholding w
  let (_, before, info) ← code.continuations.find? (·.1 == pt)
  let atCall ← (statesOf code (siteDerives src)).lookup pt
  let st := atCall.applyAll before
  let ref ← info.refs.lookup "x"
  let target ← st.singleTarget (st.canon ref)
  let old ← st.rootVer target.root
  let after := callContinuation (siteStateSetting src) st info
  let ver ← after.rootVer target.root
  return w.calls.contains pt && original.contract.ensures.length == 1 && original.carriedPosts.length == 1 &&
    info.returnClauses.isEmpty && ver != old && after.isVer ver &&
    after.isVer (State.writtenVersion (info.writeName 0) 0) && after.isVal info.result

#eval show IO Unit from do
  let got := withheldWrite writeThrough
  unless got == some true do throw <| IO.userError s!"expected a write without posts, got {reprStr got}"

/-- After withdrawing a guarantee, reconsider the remaining obligations
in the transformed states, including the written reference. -/
private def stableWrite : Option Bool := do
  let l ← (certifiedOf writeThrough).head?
  let c := soloCode secondCaseParams writeThrough l.f l.path
  let w := (l.alone secondCaseParams writeThrough).withheld
  let next := (SoloMember.iteration l.loop).refuses writeThrough l.f.name c w
  return !w.calls.isEmpty && next.rows.isEmpty && next.calls.isEmpty

#guard stableWrite == some true

example {src : Source} (m : SoloMember) (fn : String) (c : SrcCode (siteStateSetting src))
    (noStarts : c.starts = []) :
    let more := m.refuses src fn c (m.withheld src fn c)
    more.rows = [] ∧ more.calls = [] :=
  SiteWithdrawal.stable m fn c noStarts

def ambiguous : Source :=
  typedLimit [byType] (clause := ["  requires forall small(j in 0_u64..4_u64): j < mark;"])

/-- A header in whose body the step is written participates in lookup,
even when the type lookup would by itself take both arguments. -/
def enclosingLimit : Source :=
  readSource (.node "program" (judgedItems (linesBytes (bounds ++ [
    "fn fill(b: Bounds) -> result: unit pure {",
    "  for (",
    "    k in 0_u64..4_u64,",
    "    invariant forall small(j in 0_u64..k): j < 4_u64",
    "  ) {",
    "    for (",
    "      i in 0_u64..k,",
    "      apart(p, q) {",
    "        use small(b, q);",
    "      }",
    "    ) {",
    "      let seen = i;",
    "    }",
    "  }",
    "  return unit;",
    "}"]))))

/-- Check the lookup behind a rejection too: an unknown name and a missing
argument both cite PRF-2. -/
def namedFailures (src : Source) : List (String × List String × Option Nat) :=
  (certifiedOf src).flatMap fun l =>
    (l.steps.getD []).filterMap fun step =>
      match formStep (l.setting secondCaseParams src) (l.scope secondCaseParams src) 0 step with
      | .error e =>
        match e.condition with
        | .named n => some (n.name, n.found.map Lookup.tag, n.takes)
        | _ => none
      | .ok _ => none

#eval show IO Unit from do
  let got := namedFailures (typedLimit ["use small(b);"])
  unless got == [("small", ["type"], some 2)] do
    throw <| IO.userError s!"expected small by type with two arguments, got {reprStr got}"

/-- See which steps actually contribute a relation and which are discharged
by a held range fact. A successful lookup alone says neither. -/
def checkedSteps (src : Source) : List (List Bool × String) :=
  (certifiedOf src).filterMap fun loop => do
    let l := loop.alone secondCaseParams src
    let st ← l.state secondCaseParams src
    let steps ← l.steps
    let judge ← l.judge secondCaseParams src
    match judge.form steps with
    | .error e => return ([], e.describe)
    | .ok formed =>
      let held := formed.map fun step => (step.heldInstance (l.setting secondCaseParams src) st).isSome
      match judge.derive formed with
      | .error e => return (held, e.condition.tag)
      | .ok stated => return (held, toString stated.length)

def changedLimit (n : String) : Source :=
  typedLimit [byType] (first := ["  set b.limit = " ++ n ++ ";"])

def savedLimit : Source :=
  typedLimit ["use small(saved, q);"] (first := ["  let saved = b;", "  set b.limit = 0_u64;"])

def elementLimit (copy : Bool) (write : List String := []) : Source :=
  let value := if copy then "saved" else "b[0_u64]"
  let save := if copy then ["  let saved = b[0_u64];"] else []
  typedLimit ["use small(" ++ value ++ ", q);"] (first := save ++ write)
    (receiver := "b[0_u64]") (owner := "Array<Bounds, 2>")

/-- STATE-3 follows the whole-element assignment back to its source.
PRF-2 therefore instantiates the carried fact at the source offset. -/
def placedElement (index : String) (changed : Bool := false) : Source :=
  typedLimit ["use small(b[0_u64], q);"] (params := ", other: Array<Bounds, 2>")
    (first := ["  let saved = other[" ++ index ++ "];"] ++
      (if changed then ["  set saved.limit = 0_u64;"] else []) ++ ["  set b[0_u64] = saved;"])
    (receiver := "other[" ++ index ++ "]") (owner := "Array<Bounds, 2>")

/-- A call returning a fresh value with the same invariant. Only a
delivery before launch can supply a step, and only for that value. -/
def freshLimit (before : Bool) (branch : Bool := false) : Source :=
  let make := ["fn fresh() -> result: Bounds pure {", "  return Bounds(limit: 4_u64);", "}"]
  let call := "let other = fresh();"
  if branch then
    typedLimit [byType] make (first := ["  if mark < 8_u64 {", "    " ++ call, "  }"])
  else if before then
    typedLimit ["use small(other, q);"] make (first := ["  " ++ call])
  else
    typedLimit [byType] make (first := ["  set b.limit = 0_u64;"]) (inside := ["    " ++ call])

/-- Follow the same result from the call to the launch or an iteration
point. Bind that result itself when testing the fact, even after a join
where the branch's local name has gone out of scope. -/
def freshDelivery (src : Source) (inside : Bool) : Option (Bool × Bool × Bool × Bool) := do
  let l ← (certifiedOf src).head?
  let l := l.alone secondCaseParams src
  let r := (l.pair.key false).of secondCaseParams src l.f
  let (launch, _) ← r.launch.get
  let code := soloCode secondCaseParams src l.f l.path
  let (pt, _, call) ← code.continuations.find? (·.2.2.callee == "fresh")
  let id := s!"{call.site} invariant 0"
  let origin ← (LaunchRange.origins src l.f code).find? (·.id == id)
  let delivered := fun (g : Fact) => g.source == .call && g.id == id
  let member := SoloMember.iteration l.loop
  guard (member.holds l.f.name pt == inside)
  let st ← if inside then
      (r.states.get.find? fun (p, st) => member.holds l.f.name p && st.facts.any delivered).map Prod.snd
    else some launch
  let fact ← st.facts.find? delivered
  let h ← LaunchRange.capture (SiteTypes.read src) origin fact
  let .range binder c := origin.lifted.inv | none
  guard (h.receiver == call.result && c.name == "small" && fact.route.isNone)
  let name := heldName h.receiver
  let named := boundTo st name h.receiver
  guard ((h.indices named (.name name)).isSome && (h.savedRange (siteStateSetting src)).isSome)
  let held := h.instanceOf named origin.lifted.owner binder c (.name name) [.lit 64 false 1]
  let captured ← r.captured.get
  return (!fact.cond.isEmpty, launch.facts.any delivered,
    captured.any (fun x => x.fact.id == id), held.isSome)

#eval show IO Unit from do
  let checks := [
    ("before", freshLimit true, false, (false, true, true, true)),
    ("one branch", freshLimit true true, false, (true, true, false, false)),
    ("in the iteration", freshLimit false, true, (false, false, false, true))]
  let errors := checks.filterMap fun (label, src, inside, expected) =>
    let got := freshDelivery src inside
    if got == some expected then none else some s!"{label}: expected {reprStr expected}, got {reprStr got}"
  unless errors.isEmpty do throw <| IO.userError ("\n".intercalate errors)

def byPart : String := "use small(b.inner, q);"

/-- The limits of two instances must be substituted independently, even
when the name and field index coincide. -/
def gauges : Source :=
  typedLimit [byType, "use fits(short);", "use fits(long);"]
    ["struct Gauge<T: Int, const n: u64> {", "  sample: T;", "  used: u64;",
     "  invariant fits(g): g.used <= n;", "}"]
    ", short: Gauge<u8, 3>, long: Gauge<u64, 8>"

/-- Inspect the types read from the function, using the same setting as
the certificate. Neither type is supplied to the reader by this fixture. -/
def instanceInputs (src : Source) : Bool :=
  let σ := siteStateSetting src
  (certifiedOf src).any fun l =>
    let ty := (l.scope secondCaseParams src).ctx.rootTy .localInvariant []
    let admits := fun (x : String) (bits : Nat) (n : Int) =>
      (ty x).any fun t =>
        (σ.field t "sample").any (fun (i, u) => i == 0 && σ.sameTy u (σ.int bits false)) &&
        ((l.setting secondCaseParams src).declared t).any fun
          | .rel "fits" _ (.cmp .le _ (.lit 64 false k)) => k == n
          | _ => false
    let accepts := fun (v : Owned) =>
      (ty "b").any (typedHeld σ (.owned (.agg false 0 (.full v .nil))))
    admits "short" 8 3 && admits "long" 64 8 &&
      accepts (.int 64 false 4) && !accepts (.int 8 false 4)

/-- The saved name used by the step can be assigned a value in the
point frame. Read the actual launch node, not a hand-built type. -/
def savedRoot (src : Source) : Option Bool := do
  let l ← (certifiedOf src).head?
  let r := (l.pair.key false).of secondCaseParams src l.f
  let st ← l.stateWith secondCaseParams src r
  let [h] ← r.captured.get | none
  let value := Owned.agg false 0 (.full (.int 64 false 4) .nil)
  let w : SValuation :=
    { base := fun x => if x == entryVerName "b" then some value else none
      own := fun _ => none
      took := fun _ => none
      place := fun x => some { root := .binding ([], 0) x, path := [] } }
  let e ← pointEntry (siteStateSetting src) st w (heldName h.receiver)
  return h.present st && typedHeld (siteStateSetting src) e.held e.ty &&
    (siteStateSetting src).sameTy e.ty (← (l.scope secondCaseParams src).ctx.rootTy .localInvariant [] "b")

#eval show IO Unit from do
  unless savedRoot (typedLimit [byType]) == some true do
    throw <| IO.userError "expected the captured Bounds value in the point frame"
  unless instanceInputs gauges do
    throw <| IO.userError "expected Bounds(u64), Gauge<u8, 3> and Gauge<u64, 8> at their own instances"

#eval show IO Unit from do
  let checks : List (Source × List (String × List String × Option Nat)) := [
    (ambiguous, [("small", ["lexical", "type"], none)]),
    (enclosingLimit, [("small", ["lexical", "type"], none)]),
    (boxLimit [byType], [("small", [], none)]),
    (orderedLimit ["use ordered(pair, q);"], [("ordered", ["type"], some 1)])]
  let errors := checks.filterMap fun (src, wanted) =>
    let got := namedFailures src
    if got == wanted then none else some s!"expected {reprStr wanted}, got {reprStr got}"
  unless errors.isEmpty do throw <| IO.userError ("\n".intercalate errors)

#eval show IO Unit from do
  let checks := [
    ("entry", typedLimit [byType], [true], "1"),
    ("a held fact still owes the written read", typedLimit ["use small(b, a^[8_u64]);"], [true], "not derived"),
    ("returned before launch", freshLimit true, [true], "1"),
    ("returned inside the iteration", freshLimit false, [false], "not derived"),
    ("proved again", changedLimit "4_u64", [false], "1"),
    ("broken", changedLimit "0_u64", [false], "not derived"),
    ("copy", savedLimit, [true], "1"),
    ("element copy", elementLimit true, [true], "1"),
    ("placed at the same offset", placedElement "0_u64", [true], "1"),
    ("placed at another offset", placedElement "1_u64", [true], "1"),
    ("changed before placement", placedElement "1_u64" true, [false], "not derived"),
    ("other element", elementLimit false ["  set b[1_u64].limit = 0_u64;"], [true], "1"),
    ("same element", elementLimit false ["  set b[0_u64].limit = 0_u64;"], [false], "not derived"),
    ("sibling", boxLimit [byPart] ["  set b.other = 0_u64;"], [true], "1"),
    ("joined receiver after a conditional write", typedLimit [byType] (first := ["  if mark < 8_u64 {", "    set b.limit = 0_u64;", "  }"]),
      [false], "not derived"),
    ("inactive", orderedLimit [byType, byOrder], [true], "1"),
    ("active", orderedLimit [byType, byOrder] "u64", [true, false], "2")]
  let errors := checks.filterMap fun (what, src, held, result) =>
    let got := checkedSteps src
    if got == [(held, result)] then none else some s!"{what}: {reprStr got}"
  unless errors.isEmpty do throw <| IO.userError ("\n".intercalate errors)

/-- Writing an element in external storage, once at each index. The
element itself contains an array, with or without a shared handle. -/
def externalWrite (element : String) : Source :=
  readSource (.node "program" (judgedItems (linesBytes [
    "struct Bundle {",
    "  items: Array<" ++ element ++ ", 2>;",
    "}",
    "fn fill(a: &Array<Bundle, 4>, x: Bundle) -> result: unit writes(a) {",
    "  for (",
    "    i in 0_u64..4_u64,",
    "    apart(p, q) {",
    "    }",
    "  ) {",
    "    set a^[i] = x;",
    "  }",
    "  return unit;",
    "}"])))

/-- The two fields at each level share a descendant type. With no leaf
invariant there is no output, regardless of how many paths reach it. -/
def forkLimit (depth : Nat) (hasInvariant : Bool) : Source :=
  let leaf := ["struct Fork0 {", "  value: u64;"] ++
    (if hasInvariant then ["  invariant low(leaf): leaf.value < 9_u64;"] else []) ++ ["}"]
  let forks := (List.range depth).flatMap fun i => [
    "struct Fork" ++ toString (i + 1) ++ " {", s!"  left: Fork{i};", s!"  right: Fork{i};", "}"]
  typedLimit [byType] (leaf ++ forks) (", tree: Fork" ++ toString depth)

/- The two children share the count at every level. The first leaf
of the right subtree is just beyond the join's allowance. -/
#eval show IO Unit from do
  let src := forkLimit 10 false
  let σ := siteStateSetting src
  let some t := ((SiteTypes.read src).params src "fill").lookup "tree"
    | throw <| IO.userError "missing tree parameter"
  let (count, seen) := σ.countParts σ.partDepth false t []
  let last : SPath := [.field "left"] ++ List.replicate 9 (.field "right") ++ [.field "value"]
  let next : SPath := [.field "right"] ++ List.replicate 9 (.field "left") ++ [.field "value"]
  unless count == 1024 && seen.length == 12 && σ.boundsPart t last none && !σ.boundsPart t next none do
    throw <| IO.userError s!"unexpected join counts {count}, {seen.length} distinct inputs"

def forkPaths (src : Source) : Option (List (List Nat)) := do
  let l ← (certifiedOf src).head?
  let t ← (l.scope secondCaseParams src).ctx.rootTy .localInvariant [] "tree"
  let items : List (Lifted MT) := (siteStateSetting src).carries t
  return items.map fun item => item.path.map Prod.fst

#eval show IO Unit from do
  let paths := [forkPaths (forkLimit 12 false), forkPaths (forkLimit 3 true)]
  let ordered := (List.range 8).map fun i => [i / 4, i / 2 % 2, i % 2]
  unless paths == [some [], some ordered] do
    throw <| IO.userError s!"expected zero and eight paths in field order, got {reprStr paths}"

/- Nine levels give 512 paths to one invariant through 18 distinct
steps. The refusal must retain just the first excess witness [INV-2]. -/
#eval show IO Unit from do
  let src := forkLimit 9 true
  let d := SiteTypes.read src
  let some t := (d.params src "fill").lookup "tree"
    | throw <| IO.userError "missing tree parameter"
  let some (.error refusal) := d.carried? t
    | throw <| IO.userError "expected a refusal for the 512 paths"
  unless refusal.ways == 18 && refusal.paths.length == 289 && !d.ready "fill" do
    throw <| IO.userError s!"unexpected allowance: {refusal.ways} ways, {refusal.paths.length} paths"

/-- What is listed of a verdict, and whether the loop is a site. -/
def outcome (src : Source) : List (String × Bool) :=
  (certifiedOf src).map fun l =>
    (match l.verdict params src with
      | .unread => if onlyLeftOut src l then "left out" else "none"
      | .holds => "holds"
      | .rejected r => if r.rule == "PAR-3" then "PAR-3: " ++ "; ".intercalate (pairNamed src l r) else r.rule,
     (sitesOf params src).any fun s => s.form == .certified && s.fn == l.f.name && s.first == l.loop)

-- Give the inner join its own destination. If both branches end at the
-- write there is only one join, with three inputs.
def nestedSum : Source :=
  fill [] ["if i < 2_u64 {", "  if i == 0_u64 {", "    let t = i +wrap 1_u64;", "    let u = t;", "  }",
    "  let v = i;", "}", "set a^[0_u64] = i;"] (range := "3_u64")

-- Keep the comparisons, including both choices on each side. Merely
-- dropping the row after a join would also pass the rejection below.
def sumPaths (src : Source) : Bool :=
  (certifiedOf src).any fun l => ((l.ctx secondCaseParams src).accesses.filter (·.use.writes)).any fun a =>
    a.place.any fun p => (pairMerged (memberReads secondCaseParams src) true p p).any fun m =>
      let sums := m.state.nodes.filter fun n => match n.kind with
        | .val (.row r _) => (rowKeyParts r).1 == "+wrap"
        | _ => false
      sums.length == 2 && sums.all fun n =>
        let fs := m.state.facts.filter fun f => f.source == .row && f.stated.names.contains n.name
        !fs.isEmpty && fs.all fun f => f.cond.length == 2

#guard sumPaths nestedSum

def leading : Source :=
  fill row (["invariant low: i < count;", "invariant pos: 1_u64 <= words;", "let o = words * i;"] ++ guarded "o")

-- Only the range, never the leading local proofs, may help the steps.
#guard (certifiedOf leading).any fun l => (l.state secondCaseParams leading).any fun st =>
  !st.facts.any (·.source == .invariant)

-- [PRF-2] The two values are substituted in order. Only the lower-then-higher
-- instance has a true guard and bounds both iterations by transitivity.
private def orderedBound (args : String) : Source :=
  fill [s!"use small({args});"] (guarded "i" ++ ["if words < 64_u64 {", "  let seen = a^[words];", "}"])
    (clause := ["  requires forall small(k in 0_u64..count, j in 0_u64..count) when k < j: j < words;"])

-- [PRF-2] Reassigning words cannot move the bound in the requirement.
-- With count = 2 and incoming words = 2, iteration one writes the new
-- element read by iteration zero.
private def savedBound (x : String) : Source :=
  let read := if x == "saved" then ["if saved < 64_u64 {", "  let seen = a^[saved];", "}"]
              else ["let seen = a^[words];"]
  fill ["use small(q);"] ("set a^[i] = i;" :: read)
    (first := ["  let saved = words;", "  set words = 1_u64;"])
    (clause := ["  requires count <= 2_u64;", "  requires forall small(k in 0_u64..count): k < words;"])

-- [PAR-1, PAR-2] A shared choice is common to both iterations. A choice
-- on the binder can take opposite arms even at the same branch point.
private def splitAccess (test : String) : Source :=
  fill [] ["if " ++ test ++ " {", "  if i == 0_u64 {", "    set a^[0_u64] = i;", "  }",
    "} else {", "  let seen = a^[0_u64];", "}"] (range := "2_u64")

-- A read whose value escapes the addition precludes both a certificate
-- and a site [PAR-3, PAR-4]. Require the iteration to have been read even
-- where the model withholds a rejection for an unsupported accumulation.
#eval show IO Unit from do
  let src := fill [] ["set sum = sum +wrap i;", "if i < 64_u64 {", "  set a^[i] = sum;", "}"]
    (first := ["  let sum = 0_u64;"])
  let [(verdict, false)] := outcome src | throw <| IO.userError "expected one certificate and no iteration site"
  unless verdict == "left out" || verdict.startsWith "PAR-3:" do
    throw <| IO.userError s!"a certificate for a sum read by its members: {verdict}"

/-- Both members use the same saved range. [OWN-7] admits the column
comparison, and [PAR-3] can use the step multiplying the binder order. -/
def sharedStride (steps : List String) (index : String) : Source :=
  fill steps (["let o = words * i;", "if " ++ index ++ " < r^.len {",
    "  set r^[" ++ index ++ "] = i;", "}"])
    (first := outer.take 1 ++ ["  let r = &c[0_u64..4_u64];", "  for (k in 0_u64..2_u64) {"])
    (last := ["    set r = &c[1_u64..5_u64];", "  }"]) (range := "2_u64")

/-- [REF-1] At normal exit the lower iteration has shifted the range.
Its copy writes c[1], as does the higher iteration's unshifted copy. -/
def copiedExit : Source :=
  fill [] ["let r = &c[0_u64..2_u64];", "for (k in 0_u64..2_u64) {",
    "  if i == 0_u64 {", "    set r = &c[1_u64..3_u64];", "  }", "}",
    "let saved = r;", "set r = &c[0_u64..2_u64];",
    "if i < saved^.len {", "  set saved^[i] = i;", "}"]
    (first := outer.take 1) (range := "2_u64")

def expected : List (String × Source × List (String × Bool)) := [
  ("a step separates writes through a shared header", sharedStride row "o", [("holds", true)]),
  ("the shared header alone cannot separate products", sharedStride [] "o",
    [("PAR-3: write c[r 0][r 1][o], write c[r 0][r 1][o]", false)]),
  ("the basis separates binder indices through a shared header",
    sharedStride row "i", [("PRF-1", false)]),
  ("copy after normal exit before resetting the holder", copiedExit,
    [("PAR-3: write c[r 0][r 1][i], write c[r 0][r 1][i]", false)]),
  ("an external write of an aggregate of integers", externalWrite "u64", [("holds", true)]),
  ("an external write of an aggregate of handles", externalWrite "Shared<Bool>", [("holds", false)]),
  ("ordered range arguments", orderedBound "p, q", [("holds", true)]),
  ("inactive reversed range arguments", orderedBound "q, p", [("PAR-3: write a[i], read a[words]", false)]),
  ("the requirement bounds the saved value", savedBound "saved", [("holds", true)]),
  ("the requirement cannot bound the new value", savedBound "words", [("PAR-3: read a[words], write a[i]", false)]),
  ("opposite arms on a shared input", splitAccess "words == 1_u64", [("holds", true)]),
  ("opposite arms on separate binders", splitAccess "i < words", [("PAR-3: write a[0], read a[0]", false)]),
  ("a wrapping sum made only in iteration zero cannot separate two writes after the join",
    fill [] ["if i == 0_u64 {", "  let t = i +wrap 1_u64;", "  let u = t;", "}", "set a^[0_u64] = i;"]
      (range := "2_u64"), [("PAR-3: write a[0], write a[0]", false)]),
  ("the same sum under two joins", nestedSum, [("PAR-3: write a[0], write a[0]", false)]),
  ("a local proof before the first step of the body",
    fill [] ["invariant low: i < 2_u64;", "set a^[i] = i;"] (range := "2_u64"), [("holds", true)]),
  ("a product after leading local proofs, defined at entry", leading, [("holds", true)]),
  ("an unresolved proof after the loop cannot reach its certificate",
    fill [] (guarded "i") (last := ["  invariant known: 1_u64 <= words {", "    use small(a);", "  }"]),
    [("holds", true)]),
  ("one of two inner invariants fails at entry, the other still gives the separation",
    belowTen ["let m = i;", "for (", "  j in 0_u64..2_u64,", "  invariant same: m == i,",
      "  invariant low: i <= 9_u64", ") {", "  set m = m + 0_u64;", "}", "set a^[m] = i;"], [("holds", false)]),
  ("a fill the row reader does not read cannot give a rejection",
    fill [] ["let seed = i == 0_u64;", "let flags = array_filled::<Bool, 1>(value: seed);",
      "if flags[0_u64] {", "  set a^[0_u64] = i;", "}"] (range := "2_u64"), [("none", false)]),
  ("the binder's element", fill [] (guarded "i"), [("holds", true)]),
  ("one element", fill [] ["set a^[0_u64] = i;"], [("PAR-3: write a[0], write a[0]", false)]),
  ("a sum leaves the conflicting element writes for the certificate",
    fill [] ["set sum = sum +wrap i;", "set a^[0_u64] = i;"] (first := ["  let sum = 0_u64;"]),
    [("PAR-3: write a[0], write a[0]", false)]),
  ("the next iteration's element",
    fill [] ["if i < 64_u64 {", "  set a^[i] = i;", "  let k = i + 1_u64;", "  if k < 64_u64 {",
      "    let seen = a^[k];", "  }", "}"],
    [("PAR-3: read a[k], write a[i]", false)]),
  ("a step where the basis decides", fill ["use (p + 1_u64 <= q);"] (guarded "i"), [("PRF-1", false)]),
  ("a row's first element, by its step", fill row ("let o = words * i;" :: guarded "o"), [("holds", true)]),
  ("the same without the step", fill [] ("let o = words * i;" :: guarded "o"),
    [("PAR-3: write a[o], write a[o]", false)]),
  ("the next row's first element",
    fill row ["let o = words * i;", "if o < 64_u64 {", "  set a^[o] = i;", "  let e = o + words;",
      "  if e < 64_u64 {", "    let seen = a^[e];", "  }", "}"], [("PAR-3: read a[e], write a[o]", false)]),
  ("an iteration that returns",
    fill [] (guarded "i" ++ ["if i == 9_u64 {", "  return unit;", "}"]), [("holds", false)]),
  ("the binder's element after an invariant of the function",
    fill [] (guarded "i") (first := ["  invariant known: 1_u64 <= words;"]), [("holds", true)]),
  ("one element after it", fill [] ["set a^[0_u64] = i;"] (first := ["  invariant known: 1_u64 <= words;"]),
    [("PAR-3: write a[0], write a[0]", false)]),
  ("the binder's element after a local invariant with an unresolved name",
    fill [] (guarded "i") (first := ["  invariant known: 1_u64 <= words {", "    use small(words);", "  }"]),
    [("none", true)]),
  ("the binder's element after one whose step may name a type's invariant",
    fill [] (guarded "i") (first := ["  invariant known: 1_u64 <= words {", "    use small(a);", "  }"]),
    [("none", true)]),
  ("an iteration that needs its loop's own invariant for an obligation, not for the separation",
    belowTen (guarded "i" ++ ["let k = 9_u64 - i;"]), [("holds", false)]),
  ("a loop that only its own invariant separates", belowTen tenth, [("PAR-3: write a[i], read a[10]", false)]),
  ("one that a difference separates, whose domain only that invariant gives", belowTen ("let k = 9_u64 - i;" :: tenth),
    [("PAR-3: write a[i], read a[10]", false)]),
  ("one that what a call ensures separates, whose requirement only that invariant gives",
    belowTen ("limited(k: i);" :: tenth), [("PAR-3: write a[i], read a[10]", false)]),
  ("the same with the bound from a requirement",
    fill [] tenth (clause := ["  requires count <= 10_u64;"]), [("holds", true)]),
  ("an inner loop whose invariant each iteration derives",
    fill [] (["let m = 0_u64;", "for (", "  j in 0_u64..9_u64,", "  invariant low: m <= j", ") {", "  set m = j;", "}",
      "let k = i * 16_u64;", "let o = k + m;"] ++ guarded "o"), [("holds", true)]),
  ("the same with nothing said of what it leaves",
    fill [] (["let m = 0_u64;", "for (j in 0_u64..9_u64) {", "  set m = j;", "}", "let k = i * 16_u64;",
      "let o = k +wrap m;"] ++ guarded "o"), [("PAR-3: write a[o], write a[o]", false)]),
  ("two inner loops, one in the other, whose invariants each iteration derives",
    fill [] (["let m = 0_u64;", "for (", "  j in 0_u64..3_u64,", "  invariant low: m <= 3_u64", ") {",
      "  let n = 0_u64;", "  for (", "    h in 0_u64..3_u64,", "    invariant deep: n <= 3_u64", "  ) {",
      "    set n = h;", "  }", "  set m = n;", "}", "let k = i * 16_u64;", "let o = k + m;"] ++ guarded "o"),
    [("holds", true)]),
  ("an element of one parameter from one of another",
    fill [] ["if i < 64_u64 {", "  let x = b^[i];", "  set a^[i] = x;", "}"] (second := true), [("holds", true)]),
  ("the binder's element through an outer reference",
    fill [] (guarded "i" "r") (first := outer), [("holds", true)]),
  ("one element through the reference", fill [] ["set r^[0_u64] = i;"] (first := outer),
    [("PAR-3: write c[0], write c[0]", false)]),
  ("the binder's element of a run",
    fill [] (guarded "i" "r") (first := run), [("holds", true)]),
  ("one element of a run", fill [] ["set r^[0_u64] = i;"] (first := run),
    [("PAR-3: write c[0][64][0], write c[0][64][0]", false)]),
  ("the binder's element through a reference that a branch has rebound",
    fill [] (guarded "i" "r") (first := either), [("holds", true)]),
  ("a row's first element through it, by its step",
    fill row ("let o = words * i;" :: guarded "o" "r") (first := either), [("holds", true)]),
  ("one element through it", fill [] ["set r^[0_u64] = i;"] (first := either),
    [("PAR-3: write c[0], write c[0]", false)]),
  ("reading the second element of another array", readsSecond beside, [("holds", true)]),
  ("reading the second element of the array the branch selects", readsSecond either,
    [("PAR-3: read d[1], write d[i]", false)]),
  ("the binder's element through a reference that each round of a loop around this one rebinds to another shape",
    unlike "set r^[i] = i;", [("holds", true)]),
  ("one element through it, of whose target the reading says only what the rounds share",
    unlike "set r^[0_u64] = i;", [("PAR-3: write c[r 0][r 1][0], write c[r 0][r 1][0]", false)]),
  ("two reads through ranges rebound inside each iteration",
    localRange "let seen = r^[i];", [("holds", true)]),
  ("two reads through private covers", localCover "let seen = r^[i];", [("holds", true)]),
  ("different suffixes below private covers", localCover "set r^[i] = i;",
    [("PAR-3: write c[r 0][r 1][i], write c[r 0][r 1][i]", false)]),
  ("iteration zero after rebinding can write iteration one's first element",
    localRange "set r^[i] = i;", [("PAR-3: write c[r 0][r 1][i], write c[r 0][r 1][i]", false)]),
  ("a shared header with one range shape", unlike "set r^[i] = i;" "&c[1_u64..5_u64]", [("holds", true)]),
  ("one element of the shared range", unlike "set r^[0_u64] = i;" "&c[1_u64..5_u64]",
    [("PAR-3: write c[r 0][r 1][0], write c[r 0][r 1][0]", false)]),
  ("a copied inner range beside another array", localRoots "c", [("holds", true)]),
  ("a copied inner range may reach the written array", localRoots "d",
    [("PAR-3: read d[r 0][r 1][0], write d[i]", false)]),
  ("the binder's element of a parameter that is a run",
    fill [] (guarded "i") (clause := ["  requires 64_u64 <= a^.len;"]) (of := "&[u64]"), [("holds", true)]),
  ("one element of such a parameter",
    fill [] ["set a^[0_u64] = i;"] (clause := ["  requires 64_u64 <= a^.len;"]) (of := "&[u64]"),
    [("PAR-3: write a[0], write a[0]", false)]),
  ("repeated range endpoints, the binder's element", nestedRun "i", [("holds", true)]),
  ("repeated range endpoints, one element", nestedRun "0_u64",
    [("PAR-3: write c[0][64][0][64][0], write c[0][64][0][64][0]", false)]),
  ("the binder's element of a run each iteration forms alike",
    fill [] ["let m = 1_u64 + 1_u64;", "let q = &c[m..64_u64];", "if i < 62_u64 {", "  set q^[i] = i;", "}"]
      (first := outer), [("holds", true)]),
  ("the same from a value the launch gives",
    fill [] ["if words < 3_u64 {", "  let m = words + 1_u64;", "  let q = &c[m..64_u64];", "  if i < 60_u64 {",
      "    set q^[i] = i;", "  }", "}"] (first := outer), [("holds", true)]),
  ("one element of runs that start apart",
    fill [] ["if i < 60_u64 {", "  let m = i + 1_u64;", "  let q = &c[m..64_u64];", "  set q^[0_u64] = i;", "}"]
      (first := outer), [("PAR-3: write c[m][64][0], write c[m][64][0]", false)]),
  ("one constant written to one element, which may accumulate (#2150)", fill [] ["set a^[0_u64] = 7_u64;"],
    [("left out", false)]),
  ("a sum of a binding declared outside, which accumulates",
    fill [] ["set sum = sum +wrap i;"] (first := ["  let sum = 0_u64;"]), [("holds", true)]),
  ("the same operation with nothing accumulated", fill [] ("let s = i +wrap 1_u64;" :: guarded "i"),
    [("holds", true)]),
  ("the next iteration's element by a wrapping sum that does not wrap [OP-17]",
    fill [] ("let k = i +wrap 1_u64;" :: guarded "k"), [("holds", true)]),
  ("one element for each two iterations, by a quotient",
    fill [] ("let k = i / 2_u64;" :: guarded "k"), [("PAR-3: write a[k], write a[k]", false)]),
  ("one element, where a quotient of the binder is not used",
    fill [] ["let k = i / 2_u64;", "set a^[0_u64] = i;"], [("PAR-3: write a[0], write a[0]", false)]),
  ("a binding written by the only iteration", fill [] ["set s = i;"] (first := ["  let s = 0_u64;"])
    (clause := ["  requires count <= 1_u64;"]), [("holds", true)]),
  ("the same by each of two iterations", fill [] ["set s = i;"] (first := ["  let s = 0_u64;"])
    (clause := ["  requires count <= 2_u64;"]), [("PAR-3: write s, write s", false)]),
  ("an element of the only iteration", fill [] (guarded "i") (clause := ["  requires count <= 1_u64;"]),
    [("holds", true)]),
  ("one element of the only iteration, by a remainder that ends the range [OP-17]",
    fill [] ["set a^[0_u64] = i;"] (first := ["  let n = words % 2_u64;"]) (range := "n"), [("holds", true)]),
  ("a step that names a range fact, which the separation needs", limit ["use small(q);"], [("holds", true)]),
  ("a type's range invariant separates the writes from the read",
    typedLimit ["use small(b, q);"], [("holds", true)]),
  ("the same without the written instance of the type's invariant",
    typedLimit [], [("PAR-3: write a[i], read a[mark]", false)]),
  ("the type's range invariant needs its bound value",
    typedLimit ["use small(b);"], [("PRF-2", false)]),
  ("a range step cannot permit a return", typedLimit [byType] (leave := true), [("holds", false)]),
  ("the two lookups collide before counting arguments", ambiguous, [("PRF-2", false)]),
  ("a carried invariant at the part", boxLimit [byPart], [("holds", true)]),
  ("a carried invariant and an independent denial", boxLimit [byPart] (leave := true), [("holds", false)]),
  ("the container does not declare its field's invariant", boxLimit [byType], [("PRF-2", false)]),
  ("a written part with no new proof", boxLimit [byPart] ["  set b.inner.limit = 0_u64;"], [("PRF-1", false)]),
  ("a copy retains the range fact", savedLimit, [("holds", true)]),
  ("a copied element retains its path binder", elementLimit true, [("holds", true)]),
  ("placement from the same offset", placedElement "0_u64", [("holds", true)]),
  ("placement from another offset", placedElement "1_u64", [("holds", true)]),
  ("a changed copy cannot use either array's fact", placedElement "1_u64" true, [("PRF-1", false)]),
  ("a distinct literal index preserves the element",
    elementLimit false ["  set b[1_u64].limit = 0_u64;"], [("holds", true)]),
  ("a write changes the selected element",
    elementLimit false ["  set b[0_u64].limit = 0_u64;"], [("PRF-1", false)]),
  ("a new value loses it", changedLimit "0_u64", [("PRF-1", false)]),
  ("a newly proved step cannot justify a read at a different value", changedLimit "4_u64",
    [("PAR-3: write a[i], read a[mark]", false)]),
  ("an inactive step adds nothing", orderedLimit [byOrder], [("PAR-3: write a[i], read a[mark]", false)]),
  ("an inactive step beside a needed one", orderedLimit [byType, byOrder], [("holds", true)]),
  ("a relation at an integer instance", orderedLimit [byType, byOrder] "u64", [("holds", true)]),
  ("the same with a return", orderedLimit [byType, byOrder] "u64" true, [("holds", false)]),
  ("a relation on a changed field", orderedLimit [byType, byOrder] "u64"
    (first := ["  set pair.first = 1_u64;", "  set pair.second = 0_u64;"]), [("PRF-1", false)]),
  ("a proved call's result type bounds the index", callLimit true, [("holds", true)]),
  ("a call requiring the loop's own header gives no result invariant", callLimit false,
    [("PAR-3: write a[i], read a[10]", false)]),
  ("the certified loop's header is outside the step's scope",
    fill ["use local_bound(q);"] (guarded "i") (header := ["forall local_bound(j in 0_u64..i): j < i"]),
    [("PRF-2", false)]),
  ("the same without it", limit [], [("PAR-3: write a[i], read a[words]", false)]),
  ("the same step where the first element is read",
    fill ["use small(q);"] (guarded "i" ++ ["let seen = a^[0_u64];"]) (clause := small),
    [("PAR-3: write a[i], read a[0]", false)]),
  ("a step whose range fact the function has written over since",
    fill (row ++ ["use was(q);"]) ("let o = words * i;" :: guarded "o") (first := ["  set a^[0_u64] = 5_u64;"])
      (clause := ["  requires forall was(k in 0_u64..64_u64): a^[k] == k;"]), [("holds", true)]),
  ("a step of a name that no lookup finds", fill ["use none_such(q);"] (guarded "i"), [("PRF-2", false)]),
  ("no invariant declared on an array reference", fill ["use small(a);"] (guarded "i"),
    [("PRF-2", false)]),
  ("a reference supplied for an integer binder", fill ["use small(a);"] (guarded "i") (clause := small),
    [("PRF-1", false)]),
  ("an element no fact bounds", fill [] ["set a^[i] = i;"], [("holds", false)])]

/- Inactivity of the instance does not turn the written function into a
concrete instantiation of a generic body. Keep the original step indices. -/
#eval show IO Unit from do
  let checks := [
    (orderedLimit [byOrder] (readMark := false), "the certificate: redundant; disposition redundant; delete its steps"),
    (orderedLimit [byType, byOrder, byType], "step 2: repeated: step 0")]
  for (src, wanted) in checks do
    let got := (certifiedOf src).map fun l => l.verdict secondCaseParams src
    unless got.any (fun
      | .rejected r => r.rule == "PRF-1" && r.payload == wanted
      | _ => false) do
      throw <| IO.userError s!"expected {wanted}, got {reprStr got}"

/-- The code of the loop that needs its step, with its derived sites. -/
def rowCode : SiteCode :=
  siteCodeOf { source := fill row ("let o = words * i;" :: guarded "o"), params := secondCaseParams }

/-- What the judges separate at the certified loop's launch is apart, whatever
the entry receives, given that the derivation's answers are true (#2088, in the
merged states at the accesses), that what the row keeps apart is apart (#1967) and that
the references are well formed (#814). -/
theorem rowSites_separate (env : Env) (start : EntryStart) (received : start.Formed)
    (answers : SiteAnswersHold ⟨rowCode, start, received⟩ env)
    (parameters : SiteParametersApart ⟨rowCode, start, received⟩ env)
    (references : SiteReferencesHold ⟨rowCode, start, received⟩ env) :
    LaunchesSeparate (⟨rowCode, start, received⟩ : Started SiteCode) env rowCode.judges rowCode.launchView
      (launchDenotes (siteReading ⟨rowCode, start, received⟩ env)) :=
  siteCode_launchesSeparate answers parameters references

/-- Its views are of its sites' forms. -/
theorem rowSites_views : ViewsHaveTheirMembers rowCode rowCode.judges rowCode.launchView :=
  siteCode_viewsHaveTheirMembers _

/-- The programs of a list whose certificates have another verdict than the one
listed. -/
def differing (listed : List (String × Source × List (String × Bool))) : List String :=
  listed.filterMap fun (what, src, verdicts) =>
    let got := outcome src
    if got == verdicts then none
    else
      let full := (certifiedOf src).map fun l => reprStr (l.verdict params src)
      let gaps := (certifiedOf src).map fun l => (l.alone params src).unfollowed params src
      some s!"{what}: {got}, {full}, {gaps}"

#eval show IO Unit from do
  let problems := differing expected
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end SiteCertificates

namespace SiteCertificates
open Kernel
open DerivedSites (params)

-- [OP-17, STATE-2, PAR-3] The two iterations take opposite inputs of
-- the join. Only the second overwrites k. Its remainder is 1 or 0.
def joinedRemainder (d : String) : Source :=
  fill [] ["let k = 0_u64;", "if i == 1_u64 {", s!"  set k = i % {d}_u64;", "}",
    "set a^[k] = i;"] (range := "2_u64")

#eval show IO Unit from do
  let faults := differing [
    ("distinct joined offsets", joinedRemainder "2", [("holds", true)]),
    ("equal joined offsets", joinedRemainder "1", [("PAR-3: write a[k], write a[k]", false)])]
  unless faults.isEmpty do throw <| IO.userError ("\n".intercalate faults)

-- [OP-17, DER-1] The comparison with 3 is on the Ok payload. Its
-- family needs the relation between n and d, since d can be 1..16.
def checkedQuotient (factor : String) : List String := Id.run do
  let src := DerivedSites.programOf [
    "fn probe(n: u64, d: u64) -> result: unit pure contract {",
    "  requires 1_u64 <= d;", "  requires d <= 16_u64;", s!"  requires n < {factor}_u64 * d;",
    "} {", "  for (i in 0_u64..2_u64) {", "    let z = n /checked d;", "    match z {",
    "      Ok(value: k) => {", "        let a = array_filled::<u64, 4>(value: 0_u64);",
    "        let seen = a[k];", "      }", "      Err(error: err) => {", "      }", "    }",
    "  }", "  return unit;", "}"]
  let some f := src.fn? "probe" | return ["missing probe"]
  let m := SoloMember.iteration [0]
  return m.unproved params src f (soloCode params src f [m])

#eval show IO Unit from do
  let good := checkedQuotient "4"
  let bad := checkedQuotient "5"
  unless good.isEmpty && bad.length == 1 && bad.all (·.startsWith "an obligation at [0, 0, 1, 0, 1]") do
    throw <| IO.userError s!"checked quotient obligations for factors 4 and 5: {good}, {bad}"

end SiteCertificates

namespace SiteCertificates
open Kernel

/-- Use the surviving call at its real input. A missing lookup cannot
serve as evidence that the arguments meet the contract. -/
example {src : Source} (m : SoloMember) (fn : String) (c : SrcCode (siteStateSetting src))
    (atom : SiteWithdrawal.AtomicStarts c) (p : SPt) (inside : m.holds fn p = true) :
    let w := m.withheld src fn c
    let code := c.withholding w
    let derives := siteDerivationFor src code
    ∀ before info st, (p, before, info) ∈ code.owedCalls → p ∉ w.calls →
      (siteStatesOf code derives).lookup p = some st →
      callRejection derives (some (siteActs st before)) [] info = none := by
  intro w code derives before info st owed retained lookup
  exact SiteWithdrawal.retained_call (SiteWithdrawal.stable_of_atoms m fn c atom).2
    inside owed retained lookup

end SiteCertificates

namespace SiteCertificates
open Kernel

/-- The statement launch reads its first entrance on the outer path.
A later statement's own rewritten input does not supply this lookup. -/
example (prm : RowParams) (src : Source) (pair : SitePair) {first here : SPos}
    (head : pair.first.head? = some (.statement first here)) :
    let code := soloCode prm src pair.f pair.outer
    let states := siteStatesOf code (siteDerivationFor src code)
    pair.launch prm src = (states.lookup { fn := pair.f.name, pos := first }).map (·, none) := by
  unfold SitePair.launch
  rw [head]
  simp only [SoloTable.slice_eq]

/-- The loop uses the header of the independently entered iteration. -/
example (prm : RowParams) (src : Source) (pair : SitePair) (q : SPos)
    (head : pair.first.head? = some (.iteration q)) :
    let code := soloCode prm src pair.f (pair.outer ++ [.iteration q])
    let p : SPt := { fn := pair.f.name, pos := q, tag := "header" }
    pair.launch prm src =
      match (siteStatesOf code (siteDerivationFor src code)).lookup p, code.table.lookup p with
      | some st, some (.header _ _ h) => h.counted.map fun b => (st, some (b.value, b.ver))
      | _, _ => none := by
  unfold SitePair.launch
  rw [head]
  simp only [SoloTable.slice_eq]
  rfl

end SiteCertificates

namespace SiteCertificates
open Kernel

/-- Redirection skips earlier siblings even after withdrawal. The empty
edge still reads measures, and an absent first state remains absent. -/
example (prm : RowParams) (src : Source) (s : SitePair) (side : Bool)
    (first here : SPos) (different : first ≠ here)
    (path : s.path side = [.statement first here])
    (ordered : SymCode.Ordered (withheldCode prm src s.f (s.outer ++ s.path side) s.withheld))
    (present : ({ fn := s.f.name, pos := here } : SPt) ∈ (soloCode prm src s.f s.outer).order)
    (edge : ∃ i, (soloCode prm src s.f s.outer).table.find?
      (·.1 == ({ fn := s.f.name, pos := here } : SPt)) = some ({ fn := s.f.name, pos := here }, i)) :
    (s.states prm src side).lookup { fn := s.f.name, pos := here } =
      ((s.states prm src side).lookup { fn := s.f.name, pos := first }).map State.readMeasures := by
  unfold SitePair.states
  rw [path] at ordered ⊢
  exact SoloTable.later prm src s.f s.outer s.withheld first here different ordered present edge

end SiteCertificates

namespace SiteCertificates
open Kernel

/-- Starts are permitted on the rewritten path. Their arguments cannot
keep a refused operation alive after the row has been withdrawn. -/
example (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember) (m : SoloMember) :
    let c := soloCode prm src f path
    let more := m.refuses src f.name c (m.withheld src f.name c)
    more.rows = [] ∧ more.calls = [] :=
  SiteWithdrawal.stable_solo prm src f path m

end SiteCertificates

namespace SiteCertificates
open Kernel

/-- The iteration changes its header and removes its back edges. Even
with further withdrawals, every transfer still sees earlier inputs. -/
example (prm : RowParams) (src : Source) (f : SourceFn) (q : SPos) (w : Withheld)
    (order : SymCode.Ordered (siteSym prm src f)) :
    SymCode.Ordered (withheldCode prm src f [.iteration q] w) :=
  SoloTable.ordered_path prm src f [.iteration q] w order (by simp [SoloTable.Entrance])

end SiteCertificates

namespace SiteCertificates
open Kernel

/-- A private counted entry keeps its binder but cannot import a
previous iteration's invariant, write summary or next input. -/
example {src : Source} (fn : String) (q : SPos) (c : SrcCode (siteStateSetting src))
    (w : Withheld) (e : SPt) (acts : List (Act (siteStateSetting src))) (h : HeaderInfo)
    (found : c.table.find? (·.1 == ({ fn, pos := q, tag := "header" } : SPt)) =
      some ({ fn, pos := q, tag := "header" }, .header e acts h)) :
    let p : SPt := { fn, pos := q, tag := "header" }
    let code := (enterAlone src fn c (.iteration q)).withholding w
    SymCode.into code p = .header e (acts.map (Act.withholding w.rows))
      { h with writes := [], summaries := [], invariants := [] } ∧
    SymCode.nextInputs code p = [] :=
  SoloTable.iteration_entry c fn q w e acts h found

end SiteCertificates

namespace SiteCertificates
open Kernel

/-- A surviving index must have an input at the base and on every
listed back edge, even when the other candidates failed. -/
example {src : Source} {fn : String} {m : SoloMember} {c : SrcCode (siteStateSetting src)}
    {dropped : List (SPt × Nat)} {before after : List SPt} {p e q : SPt}
    {acts back : List (Act (siteStateSetting src))} {h : HeaderInfo} {inv : HeaderInvariant} {k : Nat}
    (order : c.order = before ++ p :: after)
    (edge : SymCode.into c p = .header e acts h)
    (listed : (p, Into.header e acts h) ∈ c.table)
    (mine : m.holds fn p = true) (candidate : (inv, k) ∈ h.invariants.zipIdx)
    (kept : (p, k) ∉ underived src fn m c dropped)
    (next : (q, back) ∈ (c.nexts.lookup p).getD []) :
    ((siteHeaderWalk src fn m c dropped before).1.lookup e).isSome = true ∧
    ((siteHeaderWalk src fn m c dropped c.order).1.lookup q).isSome = true := by
  obtain ⟨_, base, _⟩ := SiteWithdrawal.base_checked order edge mine candidate kept
  obtain ⟨_, step, _⟩ := SiteWithdrawal.next_checked listed mine candidate kept next
  simp [base, step]

end SiteCertificates

namespace SiteCertificates
open Kernel

/-- Both checks must come from one round, including when the initial
withdrawals already contain entries left by an earlier call refusal. -/
example {src : Source} {fn : String} {m : SoloMember} {c : SrcCode (siteStateSetting src)}
    {dropped : List (SPt × Nat)} {before after : List SPt} {p e : SPt}
    {acts : List (Act (siteStateSetting src))} {h : HeaderInfo} {inv : HeaderInvariant} {k : Nat}
    (order : c.order = before ++ p :: after)
    (edge : SymCode.into c p = .header e acts h)
    (listed : (p, Into.header e acts h) ∈ c.table)
    (mine : m.holds fn p = true) (candidate : (inv, k) ∈ h.invariants.zipIdx)
    (kept : (p, k) ∉ undrawn src fn m c (innerInvariants fn m c + 1) dropped) :
    ∃ prior, dropped ⊆ prior ∧
      underived src fn m c prior = undrawn src fn m c (innerInvariants fn m c + 1) dropped ∧
      ((siteHeaderWalk src fn m c prior before).1.lookup e).isSome = true ∧
      ∀ pair ∈ (c.nexts.lookup p).getD [],
        ((siteHeaderWalk src fn m c prior c.order).1.lookup pair.1).isSome = true := by
  obtain ⟨prior, subset, last, ⟨_, base, _⟩, backs⟩ :=
    SiteWithdrawal.last_batches order edge listed mine candidate kept
  refine ⟨prior, subset, last, by simp [base], ?_⟩
  rintro ⟨q, back⟩ next
  obtain ⟨_, found, _⟩ := backs q back next
  simp [found]

end SiteCertificates

namespace SiteCertificates
open Kernel

/-- No additional header loss can be exposed by running another round
after the actual budget, including with repeated initial withdrawals. -/
example (src : Source) (fn : String) (m : SoloMember) (c : SrcCode (siteStateSetting src))
    (old : List (SPt × Nat)) :
    let final := undrawn src fn m c (innerInvariants fn m c + 1) (old ++ old)
    underived src fn m c final = final :=
  SiteWithdrawal.headers_stable src fn m c (old ++ old)

/-- In particular, the surviving candidate's base and all its back
edges can be checked with the final exclusions themselves. -/
example {src : Source} {fn : String} {m : SoloMember} {c : SrcCode (siteStateSetting src)}
    {old : List (SPt × Nat)} {before after : List SPt} {p e : SPt}
    {acts : List (Act (siteStateSetting src))} {h : HeaderInfo} {inv : HeaderInvariant} {k : Nat}
    (order : c.order = before ++ p :: after)
    (edge : SymCode.into c p = .header e acts h)
    (mine : m.holds fn p = true) (candidate : (inv, k) ∈ h.invariants.zipIdx)
    (kept : (p, k) ∉ undrawn src fn m c (innerInvariants fn m c + 1) old) :
    let final := undrawn src fn m c (innerInvariants fn m c + 1) old
    ((siteHeaderWalk src fn m c final before).1.lookup e).isSome = true ∧
      ∀ pair ∈ (c.nexts.lookup p).getD [],
        ((siteHeaderWalk src fn m c final c.order).1.lookup pair.1).isSome = true := by
  obtain ⟨⟨_, base, _⟩, backs⟩ :=
    SiteWithdrawal.stable_batches order edge mine candidate kept
  refine ⟨by simp [base], ?_⟩
  rintro ⟨q, back⟩ next
  obtain ⟨_, found, _⟩ := backs q back next
  simp [found]

end SiteCertificates

namespace SiteCertificates
open Kernel

/-- A withheld call forces rechecking headers on the code with its
posts removed, retaining the original numbering of the invariants. -/
example (src : Source) (fn : String) (m : SoloMember) (c : SrcCode (siteStateSetting src))
    (p : SPt) (gone : p ∈ (m.withheld src fn c).calls) :
    let w := m.withheld src fn c
    underived src fn m (c.withholding { w with headers := [] }) w.headers = w.headers := by
  rcases SiteWithdrawal.withheld_headers src fn m c with unchanged | stable
  · rw [unchanged] at gone
    cases gone
  · exact stable

end SiteCertificates

namespace SiteCertificates
open Kernel

/-- On the actual rewritten path, only a retained call can use the
final round to discharge the check at its argument state. -/
example (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember)
    (m : SoloMember) (p : SPt) (inside : m.holds f.name p = true) :
    let w := m.withheld src f.name (soloCode prm src f path)
    let code := withheldCode prm src f path w
    ∀ before info st, (p, before, info) ∈ code.owedCalls → p ∉ w.calls →
      (siteStatesOf code (siteDerivationFor src code)).lookup p = some st →
      callRejection (siteDerivationFor src code) (some (siteActs st before)) [] info = none := by
  intro w code before info st owed retained lookup
  exact SiteWithdrawal.solo_call_checked prm src f path m inside owed retained lookup

/-- Call requirements and carried parameter invariants use ordinary
row selection even when the site also checks scaled certificates. -/
example {src : Source} (c : SrcCode (siteStateSetting src)) (st : State (siteStateSetting src))
    (info : CallInfo (siteStateSetting src)) (laws : StateLaws (siteStateSetting src))
    (published : QuotientProof.Published st.facts) :
    CallViewSound st info (siteDerivationFor src c) :=
  SiteWithdrawal.site_call_sound c laws published

/-- A value-only row without a table operation needs neither an
argument comparison nor a return-clause read from the caller. -/
example {R : Reader} {src : SourceProgram} {st : State (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a : ArrivalAt (R.setting src)} {v : SValuation} {params : List (RootEntry (R.setting src).toRelSetting)}
    {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {events : List RowEvent}
    {targs : List String} {ws : List Owned} {r : Owned}
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) (wf : st.WellFormed = true)
    (cover : CoversUnder (R.setting src) st a v) (folds : StoresFold a)
    (formed : info.formedIn st = true) (edges : DescribeProof.CallEdges.Given (R.stateParams src) before info)
    (args : ReturnArgs (R.setting src) st info v params) (helds : params.map (·.held) = ws.map Held.owned)
    (here : CalledInPlace R src m s f info.callee targs a.store events r)
    (ran : (R.params src).operation info.callee targs ws = .ok r)
    (plain : (R.setting src).rowOp info.callee = none) :
    let b := { a with history := R.history src (m.afterRow s a.store events).trace }
    ∃ w, CoversUnder (R.setting src) (callContinuation (R.setting src) st info.withoutPosts) b w ∧
      FromCall st info.withoutPosts a b (.owned r) (· = v) w := by
  obtain ⟨w, covered, fromCall, _⟩ := SiteWithdrawal.in_place_without_posts reads laws wf cover folds
    formed edges args helds here ran (by intro op linked; rw [plain] at linked; cases linked)
  exact ⟨w, covered, fromCall⟩

/-- A linked row with no entry clauses still has to deliver the
operation's actual value, without a separate rowExecuted premise. -/
example {R : Reader} {src : SourceProgram} {st : State (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a : ArrivalAt (R.setting src)} {v : SValuation} {params : List (RootEntry (R.setting src).toRelSetting)}
    {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {events : List RowEvent}
    {targs : List String} {ws : List Owned} {r : Owned}
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) (wf : st.WellFormed = true)
    (cover : CoversUnder (R.setting src) st a v) (folds : StoresFold a)
    (formed : info.formedIn st = true) (edges : DescribeProof.CallEdges.Given (R.stateParams src) before info)
    (args : ReturnArgs (R.setting src) st info v params) (helds : params.map (·.held) = ws.map Held.owned)
    (here : CalledInPlace R src m s f info.callee targs a.store events r)
    (ran : (R.params src).operation info.callee targs ws = .ok r)
    {op : String} (linked : (R.setting src).rowOp info.callee = some op)
    (empty : entryClauses (R.setting src) info.sig = []) :
    let b := { a with history := R.history src (m.afterRow s a.store events).trace }
    ∃ w, CoversUnder (R.setting src) (callContinuation (R.setting src) st info.withoutPosts) b w ∧
      FromCall st info.withoutPosts a b (.owned r) (· = v) w := by
  obtain ⟨w, covered, fromCall, _⟩ := SiteWithdrawal.in_place_without_posts reads laws wf cover folds
    formed edges args helds here ran (by
      intro other found clause mem
      rw [linked] at found
      cases found
      rw [empty] at mem
      cases mem)
  exact ⟨w, covered, fromCall⟩

/-- Only the callee's installed observations have been checked. The
projected call must compare the caller's arguments in its own store. -/
example {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    {g : SourceFn} (hg : g ∈ (R.source src).fns) {sig : EntrySig (R.setting src)}
    (entry : (R.stateParams src).entry g = some sig)
    (clauses : ∀ d, (R.stateParams src).declared g.name = some d → ParameterClausesAgree sig d)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (edges : DescribeProof.CallEdges.Given (R.stateParams src) before info) (callee : info.callee = g.name)
    {st : State (R.setting src)} {v : SValuation} {params : List (RootEntry (R.setting src).toRelSetting)}
    {a : ArrivalAt (R.setting src)} (args : ReturnArgs (R.setting src) st info v params)
    (arrived : EntryFrame.Arrived params sig a) {s : Store}
    (held : ∀ e ∈ params, FramesAlike.HeldAgree s a.store e.held)
    (constants : ConstantsKept (R.setting src).toRelSetting s a.store)
    {parts : List ComparedPart}
    (located : comparisonParts (R.setting src) sig a.entry (entryFrame (R.setting src) sig a).roots = some parts)
    (apart : ComparedPart.separated parts = true) :
    callCompared (R.setting src) st info.withoutPosts v s params = true := by
  apply SiteWithdrawal.compared_from_installation accepts reads hg entry clauses edges callee args arrived held constants
  unfold comparedApart
  exact (Option.any_eq_true _ _).mpr ⟨parts, located, by simpa only [List.append_nil] using apart⟩

/-- The comparison uses the same pre-call store and parameters. The
caller supplies no correspondence between the two sets of resolved parts. -/
example {σ : StateSetting} (info : CallInfo σ) {decl : EntrySig σ}
    (formed : decl.formed = true) (same : info.sig.params = decl.params)
    (s : Store) (args : List (RootEntry σ.toRelSetting)) (refs : List ComparedPart)
    (found : comparisonParts σ info.sig s args = some refs) :
    ∃ kept, comparisonParts σ info.withoutPosts.sig s args = some kept ∧ kept.Sublist refs :=
  SiteWithdrawal.retained_parts info formed same s args refs found

/-- A retained path uses the same evaluated positions even when
the parameter carries type invariants of its own. -/
example {σ : StateSetting} (info : CallInfo σ) (x : String) (eval : Term → Option Int) :
    ((formalReads σ info.withoutPosts.sig x).regions σ eval true).Sublist
      ((formalReads σ info.sig x).regions σ eval true) :=
  SiteWithdrawal.retained_regions info x eval true

/-- Dropping the middle contract observation keeps both surrounding
parts and the by-value argument. -/
example (r dropped w arg : ComparedPart)
    (checked : ComparedPart.separated [r, dropped, w, arg] = true) :
    ComparedPart.separated [r, w, arg] = true := by
  have keep : [r, w].Sublist [r, dropped, w] :=
    .cons_cons r (.cons dropped (List.Sublist.refl [w]))
  exact SiteWithdrawal.separated_retained keep [arg] checked

/-- Only the projected return is available, with no sources for dropped
clauses. Each original written region still uses this return store. -/
example {σ : StateSetting} {st : State σ} {info : CallInfo σ} {a b : ArrivalAt σ}
    {v : SValuation} {args : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (returned : CallReturned σ st info.withoutPosts v a b args result)
    (passed : ReturnArgs σ st info v args) (typed : ResultEntry σ info result) :
    ∃ w, CoversUnder σ (callContinuation σ st info.withoutPosts) b w ∧
      FromCall st info.withoutPosts a b result.held (· = v) w ∧ CallInputs st info b w := by
  obtain ⟨w, covered, kept, value, inputs⟩ :=
    SiteWithdrawal.return_without_posts laws wf formed cover returned passed typed
  exact ⟨w, covered, ⟨⟨v, rfl, cover, kept⟩, value, inputs⟩, inputs⟩

end SiteCertificates
