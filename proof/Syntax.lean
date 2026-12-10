import Overlay
import Whitefoot.Delivery
import Whitefoot.Example
import Fixtures.SyntaxStatementChecks

/-!
`lake exe syntax`, run from this directory, checks the model of the
lexical structure and the grammar of `spec/next/` (part L2) three ways.

1. It reads the `wf-ebnf` fences of `../spec/next/kernel-spec.md` and
   compares each production, in document order, with the grammar data of
   `Whitefoot/Grammar.lean`: its name, its owning rule and the structure of
   its right-hand side. It compares the worked example's fence in
   `../spec/next/kernel-appendix.md` with `Whitefoot/Example.lean` too.
2. It checks that the grammar data is strong LL(2) (`strongLL2`), and prints
   each decision whose arms share a `SELECT_2` row.
3. It judges every conformance case of the overlay, which `Overlay.load`
   has `.github/check-spec-next.py --overlay` write from the manifest and the
   draft's verdict ledger and reads, by the syntactic stages,
   and compares the result with the case's expected verdict. An accept or run case, and a reject case
   whose rule a later stage judges, passes every syntactic stage. A reject
   case whose rule is a lexical or grammar rule fails, in some segment or
   stage, a judgment of a class that the rule's conditions belong to: raw
   lexical formation, terminal membership, the value of a literal,
   derivation or the canonical rendering. Which rule a class's failure cites,
   and which of several defects comes first, attribute a rejection and are
   not compared. A case `Whitefoot/waiting.txt` lists is compared with the
   rule that file gives it, the one the draft's text cites, which the
   ledger does not hold while the draft front end does not reach it; a
   listed case whose overlay already cites that rule is a difference, so a
   line leaves the list when its entry enters the ledger or its case
   changes.

It exits 1 on any difference, and prints the cases it leaves uncompared.
-/

open Kernel

/-- A string of characters. -/
def ofChars (cs : List Char) : String := cs.foldl String.push ""

/-- A string without its leading and trailing whitespace. -/
def trimChars (s : String) : String :=
  ofChars ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- A token of the EBNF of a fence. -/
inductive ETok where
  | str (s : String)
  | name (s : String)
  | lp
  | rp
  | bar
  | quest
  | star
  | plus
  deriving Repr, BEq

/-- The tokens of an EBNF right-hand side. -/
partial def lexEbnf (cs : List Char) (acc : Array ETok) : Except String (Array ETok) :=
  match cs with
  | [] => .ok acc
  | c :: rest =>
    if c.isWhitespace then lexEbnf rest acc
    else if c == '"' then
      let body := rest.takeWhile (· != '"')
      match rest.drop body.length with
      | _ :: more => lexEbnf more (acc.push (.str (ofChars body)))
      | [] => .error "an unterminated quoted atom"
    else if c.isAlpha || c == '_' then
      let w := cs.takeWhile fun x => x.isAlphanum || x == '_'
      lexEbnf (cs.drop w.length) (acc.push (.name (ofChars w)))
    else
      match c with
      | '(' => lexEbnf rest (acc.push .lp)
      | ')' => lexEbnf rest (acc.push .rp)
      | '|' => lexEbnf rest (acc.push .bar)
      | '?' => lexEbnf rest (acc.push .quest)
      | '*' => lexEbnf rest (acc.push .star)
      | '+' => lexEbnf rest (acc.push .plus)
      | _ => .error s!"the character {c}"

/-- The terminal or production a name in a fence denotes. -/
def nameNode (n : String) : Ebnf :=
  match n with
  | "IDENT" => .term .ident
  | "TYPEID" => .term .typeid
  | "LABEL" => .term .label
  | "OPNAME" => .term .opname
  | "STRING" => .term .string
  | "literal" => .term .literal
  | _ => .ref n

/-- Whether a token begins a primary. -/
def beginsPrimary : Option ETok → Bool
  | some (.str _) | some (.name _) | some .lp => true
  | _ => false

mutual
/-- A choice: sequences separated by `|`; one sequence alone is itself. -/
partial def pAlt (ts : Array ETok) (i : Nat) : Except String (Ebnf × Nat) := do
  let (first, j) ← pSeq ts i
  let mut arms := #[first]
  let mut k := j
  while ts[k]? == some ETok.bar do
    let (a, k') ← pSeq ts (k + 1)
    arms := arms.push a
    k := k'
  return (if arms.size == 1 then first else .alt arms.toList, k)

/-- A sequence of one or more repeated primaries; one alone is itself. -/
partial def pSeq (ts : Array ETok) (i : Nat) : Except String (Ebnf × Nat) := do
  let mut items : Array Ebnf := #[]
  let mut k := i
  while beginsPrimary ts[k]? do
    let (x, k') ← pPost ts k
    items := items.push x
    k := k'
  match items.toList with
  | [] => throw s!"an empty sequence at token {k}"
  | [x] => return (x, k)
  | xs => return (.seq xs, k)

/-- A primary followed by any `?`, `*` and `+`. -/
partial def pPost (ts : Array ETok) (i : Nat) : Except String (Ebnf × Nat) := do
  let (x, j) ← pPrim ts i
  let mut e := x
  let mut k := j
  let mut going := true
  while going do
    match ts[k]? with
    | some .quest =>
      e := .opt e
      k := k + 1
    | some .star =>
      e := .star e
      k := k + 1
    | some .plus =>
      e := .plus e
      k := k + 1
    | _ => going := false
  return (e, k)

/-- A quoted atom, a name, or a parenthesized choice. -/
partial def pPrim (ts : Array ETok) (i : Nat) : Except String (Ebnf × Nat) := do
  match ts[i]? with
  | some (.str s) => return (if s == "[0-9]+" then .term .digits else .term (.fixed s), i + 1)
  | some (.name n) => return (nameNode n, i + 1)
  | some .lp =>
    let (x, k) ← pAlt ts (i + 1)
    if ts[k]? == some ETok.rp then return (x, k + 1) else throw s!"no `)` at token {k}"
  | _ => throw s!"no primary at token {i}"
end

/-- The productions of every `wf-ebnf` fence of a document, in order, each
with its fence's rule. -/
def fenceProductions (text : String) : Except String (List Production) := do
  let mut out : Array Production := #[]
  let mut rule : Option String := none
  let mut cur : Option (String × String) := none
  for line in text.splitOn "\n" do
    if line.startsWith "```wf-ebnf" then
      rule := some (trimChars (ofChars (line.toList.drop 10)))
    else if line.startsWith "```" then
      if let (some r, some (n, body)) := (rule, cur) then
        let ts ← lexEbnf body.toList #[]
        let (e, k) ← pAlt ts 0
        if k != ts.size then throw s!"{n}: tokens left after its right-hand side"
        out := out.push { name := n, owner := r, rhs := e }
      rule := none
      cur := none
    else if let some r := rule then
      let parts := line.splitOn ":="
      if !line.startsWith " " && parts.length ≥ 2 then
        if let some (n, body) := cur then
          let ts ← lexEbnf body.toList #[]
          let (e, k) ← pAlt ts 0
          if k != ts.size then throw s!"{n}: tokens left after its right-hand side"
          out := out.push { name := n, owner := r, rhs := e }
        cur := some (trimChars (parts.headD ""), ":=".intercalate (parts.drop 1))
      else if let some (n, body) := cur then
        cur := some (n, body ++ " " ++ line)
  return out.toList

/-- The differences between the fences' productions and the grammar data. -/
def fenceDifferences (fromDoc : List Production) : List String :=
  let n := max fromDoc.length grammar.length
  (List.range n).filterMap fun i =>
    match fromDoc[i]?, grammar[i]? with
    | some d, some g =>
      if d.name != g.name then some s!"production {i}: the document has {d.name}, the data {g.name}"
      else if d.owner != g.owner then some s!"{d.name}: the document's rule is {d.owner}, the data's {g.owner}"
      else if reprStr d.rhs != reprStr g.rhs then
        some s!"{d.name}: the document has {reprStr d.rhs}\n  the data has {reprStr g.rhs}"
      else none
    | some d, none => some s!"production {i}: the document has {d.name}, the data has none"
    | none, some g => some s!"production {i}: the data has {g.name}, the document has none"
    | none, none => none

/-- What a judgment gives a case: a syntactic class that fails, or a pass of
every syntactic stage, which leaves the verdict to a later stage. -/
inductive CaseOutcome where
  | fails (c : SyntaxClass)
  | later
  deriving BEq, Repr

/-- The rules that own a production of the grammar. -/
def productionOwners : List String := (grammar.map (·.owner)).eraseDups

/-- The outcomes under which a case that a rule rejects agrees with the
syntactic stages: each class that the rule's conditions fall in, and a pass
when a later stage judges one of them. -/
def ruleOutcomes (r : String) : List CaseOutcome :=
  match r with
  | "FORM-1" => [.fails .raw, .fails .derivation]
  | "FORM-2" => [.fails .rendering]
  | "FORM-3" => [.fails .raw, .fails .membership, .fails .derivation]
  | "FORM-4" => [.fails .raw]
  | "FORM-5" => [.fails .raw, .fails .membership, .fails .derivation]
  | "FORM-7" => [.fails .value]
  | "FORM-8" => [.fails .raw]
  | "GRAM-1" => [.fails .membership]
  | "GRAM-2" | "GRAM-3" | "GRAM-4" | "GRAM-5" | "GRAM-9" => [.fails .derivation]
  | "MOD-13" => [.fails .derivation, .later]
  | _ => if productionOwners.contains r then [.fails .derivation, .later] else [.later]

/-- The rules a semantic judgment of part L2 owns that need a context of the
later parts, whose cases are counted, not compared, beyond their syntax. -/
def contextRules : List String := ["GRAM-6", "GRAM-8", "GRAM-12", "GRAM-14", "GIVE-2"]

/-- The bytes of a file. -/
def readBytes (path : System.FilePath) : IO Bytes := do
  return (← IO.FS.readBinFile path).toList.map (·.toNat)

/-- The records of a case: its file, or the `.wf`, `.wfm` and `.wfg` files
under its directory, in path order. -/
def caseRecords (source : String) : IO (List (String × RecordKind × Bytes)) := do
  let path : System.FilePath := "../" ++ source
  if ← path.isDir then
    let files ← System.FilePath.walkDir path
    let mut out := #[]
    for f in files.qsort (fun a b => decide (a.toString < b.toString)) do
      match f.extension with
      | some "wf" | some "wfm" => out := out.push (f.toString, RecordKind.source, ← readBytes f)
      | some "wfg" => out := out.push (f.toString, RecordKind.graph, ← readBytes f)
      | _ => pure ()
    return out.toList
  else
    return [(source, .source, ← readBytes path)]

/-- A failure as a short line. -/
def showFailure (f : SyntaxFailure) : String :=
  let what := if f.what.toList.length > 60 then ofChars (f.what.toList.take 60) ++ "..." else f.what
  s!"{repr f.cls} {f.rule} at {f.start}..{f.stop}: {what}"

/-- The first offset at which two byte sequences differ. -/
def firstDifference : List Nat → List Nat → Nat → Nat
  | a :: xs, b :: ys, i => if a == b then firstDifference xs ys (i + 1) else i
  | _, _, i => i

/-- Bytes shown on one line, LF written `\n`. -/
def showBytes (bs : List Nat) : String :=
  bs.foldl (fun s b => if b == 0x0A then s ++ "\\n" else s.push (Char.ofNat b)) ""

/-- What the syntactic stages and GIVE-1 give a case. -/
structure CaseJudgment where
  /-- Each failing segment of any record; when every segment passes, each
  record whose complete derivation fails; when every record derives, each
  record whose bytes differ from its canonical rendering. -/
  units : List (String × List SyntaxFailure)
  /-- When every syntactic stage passes, GIVE-1's failures. -/
  give : List String

/-- The judgment of a case's records. -/
def judgeCase (records : List (String × RecordKind × Bytes)) : CaseJudgment :=
  let verdicts := records.map fun (name, kind, bs) => (name, bs, judgeRecord kind bs)
  let segs := verdicts.flatMap fun (name, _, v) =>
    match v with
    | .segment fs => fs.map fun f => (name, f)
    | _ => []
  if !segs.isEmpty then { units := segs, give := [] }
  else
    let complete := verdicts.filterMap fun (name, _, v) =>
      match v with
      | .complete e => some (name, [e])
      | _ => none
    if !complete.isEmpty then { units := complete, give := [] }
    else
      let trees := verdicts.filterMap fun (name, bs, v) =>
        match v with
        | .derived t _ => some (name, bs, t)
        | _ => none
      let rendered := trees.filterMap fun (name, bs, t) =>
        let r := bytesOf (rendering t)
        if r == bs then none
        else
          let i := firstDifference bs r 0
          let what := s!"has `{showBytes ((bs.drop i).take 24)}`, renders `{showBytes ((r.drop i).take 24)}`"
          let f : SyntaxFailure := ⟨.rendering, "FORM-2", i, i, what⟩
          some (name, [f])
      if !rendered.isEmpty then { units := rendered, give := [] }
      else { units := [], give := trees.flatMap fun (_, _, t) => giveFailures t }

/-- The classes a failing unit admits. -/
def unitClasses (fs : List SyntaxFailure) : List SyntaxClass := (fs.map (·.cls)).eraseDups

/-- The comparison of one case: a difference, or none. -/
def compareCase (expect : String) (rejections : List (List String)) (j : CaseJudgment) : Option String :=
  let units := j.units
  let model : List CaseOutcome :=
    if units.isEmpty then [.later] else (units.flatMap fun (_, fs) => unitClasses fs).eraseDups.map .fails
  let shown := if units.isEmpty then
      (if j.give.isEmpty then "passes every syntactic stage and GIVE-1"
       else s!"passes every syntactic stage, fails GIVE-1: {j.give.headD ""}")
    else "; ".intercalate (units.take 3 |>.map fun (n, fs) => s!"{(n.splitOn "/").getLast!}: {showFailure fs.head!}")
  if expect == "accept" || expect == "run" then
    if units.isEmpty && j.give.isEmpty then none else some s!"expected {expect}, the model {shown}"
  else
    let allowed := rejections.map fun rs => (rs.flatMap ruleOutcomes).eraseDups
    let eachMet := allowed.all fun a => a.any model.contains
    let eachUnit := units.all fun (_, fs) =>
      (unitClasses fs).any fun c => allowed.any fun a => a.contains (.fails c)
    let giveOnly := !rejections.isEmpty && rejections.all (· == ["GIVE-1"])
    if eachMet && eachUnit && (!giveOnly || !j.give.isEmpty) then none
    else some s!"expected a rejection by {rejections}, the model {shown}"

open SyntaxStatementChecks (checkRoundLiteral isFloatLiteral floatValue?)

/-- Whether `RoundBinaryExact`'s two sides agree at nonzero bits `c`, given
what `roundBinary` gives the rational. -/
def rbAgrees (r : Option FloatBits) (f : FloatFmt) (neg : Bool) (x : Ratio) (c : FloatBits) : Bool :=
  (r == some c) == (c.valid f && c.neg == neg && c.holds f x)

/-- The floor of the binary logarithm of a positive rational, stepped from an
estimate, apart from `floorLog`. -/
def rbLog2 (x : Ratio) : Int := Id.run do
  let mut g : Int := (Nat.log2 x.num : Int) - (Nat.log2 x.den : Int)
  for _ in [0:8] do
    if !Ratio.le (Ratio.ofBinary 1 g) x then g := g - 1
  for _ in [0:8] do
    if Ratio.le (Ratio.ofBinary 1 (g + 1)) x then g := g + 1
  return g

/-- `RoundBinaryExact` at one rational: whether both sides agree at the bits
`roundBinary` gives, the bits beside them, those beside the bits an
independent search finds, the least subnormal and the largest finite value;
and whether, between the least subnormal's interval and the largest value's,
one of those bits holds the rational. -/
def rbCheck (f : FloatFmt) (neg : Bool) (x : Ratio) : Bool × Bool :=
  let p := f.prec
  let r := roundBinary f neg x
  let top : FloatBits := { neg, m := pow2 p - 1, q := f.emax - (p - 1 : Nat) }
  let least : FloatBits := { neg, m := 1, q := f.qmin }
  let beside := fun (b : FloatBits) =>
    [b, { b with m := b.m - 1 }, { b with m := b.m + 1 }, { b with m := b.m + 2 },
     { b with m := pow2 (p - 1), q := b.q + 1 }, { b with m := pow2 p - 1, q := b.q - 1 },
     { b with neg := !b.neg }]
  let g := rbLog2 x
  let q := max (g - (p - 1 : Nat)) f.qmin
  let s := Ratio.ofBinary 1 (-q)
  let found : FloatBits := { neg, m := x.num * s.num / (x.den * s.den), q }
  let fromR := match r with
    | some b => beside b
    | none => []
  let cs := ([top, least] ++ fromR ++ beside found ++ beside { found with m := found.m - 1 }).filter (·.m != 0)
  let logOk := Ratio.le (Ratio.ofBinary 1 g) x && Ratio.lt x (Ratio.ofBinary 1 (g + 1))
  let inRange := Ratio.lt (least.lower f) x && Ratio.lt x top.upper
  (logOk && cs.all (rbAgrees r f neg x), !inRange || cs.any fun c => c.valid f && c.holds f x)

/-- What the dense sample found of one family. -/
structure RbTally where
  points : Nat := 0
  disagree : Nat := 0
  uncovered : Nat := 0
  firsts : Array String := #[]

/-- The tally with one rational checked; `label` names it where it fails. -/
def RbTally.add (t : RbTally) (f : FloatFmt) (neg : Bool) (x : Ratio) (label : Unit → String) : RbTally :=
  let (ok, covered) := rbCheck f neg x
  let t := { t with points := t.points + 1,
                    disagree := if ok then t.disagree else t.disagree + 1,
                    uncovered := if covered then t.uncovered else t.uncovered + 1 }
  if (ok && covered) || t.firsts.size ≥ 3 then t
  else
    let fmt := if f == .f32 then "f32" else "f64"
    { t with firsts := t.firsts.push s!"{label ()} {fmt} neg={neg} agrees={ok} covered={covered}" }

/-- One family's line. -/
def rbLine (what : String) (t : RbTally) (stopped : Bool) (ms : Nat) : String :=
  s!"rounding: {what}: {t.points} points, {t.disagree} disagree, {t.uncovered} uncovered, {ms} ms" ++
    (if stopped then ", stopped at the deadline" else "") ++
    (if t.firsts.isEmpty then "" else s!"; first: {t.firsts.toList}")

/-- Coefficients of 8 to 18 digits around powers of two and ten. -/
def rbLongCoefficients : List Nat :=
  (List.range 16).flatMap fun j =>
    [2 ^ 53 + j, 2 ^ 54 + 2 * j + 1, 10 ^ 16 + j, 10 ^ 17 + 10 * j + 5, 3 * 2 ^ 52 + j,
     2 ^ 24 + j, 2 ^ 25 + 2 * j + 1, 10 ^ 7 + j, 10 ^ 8 + 10 * j + 5]

/-- Decimals `c * 10 ^ e` near the ends of both formats' ranges. -/
def rbNamed : List (Nat × Int) :=
  [(22250738585072011, -324), (22250738585072012, -324), (22250738585072014, -324),
   (49406564584124654, -340), (24703282292062327, -340), (24703282292062328, -340),
   (17976931348623157, 292), (17976931348623158, 292), (17976931348623159, 292),
   (179769313486231580793728971405301, 276), (179769313486231580793728971405302, 276),
   (34028235, 31), (34028236, 31), (340282356779733661637539395458142568448, 0),
   (117549435, -46), (14, -46), (7, -46), (7006492321624085, -61), (7006492321624086, -61),
   (1401298464324817, -60)]

/-- The exponents of the dyadic family: around the least subnormal, the
largest finite value and one, and every 13th between. -/
def rbExponents (f : FloatFmt) : List Int :=
  let p := f.prec
  let lo : Int := f.qmin - 6
  let hi : Int := f.emax - (p - 1 : Nat) + (p : Int) + 6
  (List.range (p + 13)).map (fun (i : Nat) => lo + (i : Int)) ++
    (List.range (p + 13)).map (fun (i : Nat) => hi - ((p + 12 : Nat) : Int) + (i : Int)) ++
    (List.range 81).map (fun (i : Nat) => (i : Int) - 40) ++
    (List.range ((hi - lo).toNat / 13 + 1)).map (fun (i : Nat) => lo + 13 * (i : Int))

/-- The dense sample of `RoundBinaryExact` over both formats: decimals
`c * 10 ^ e` for c in 1..999, for the long coefficients and near the ends of
the ranges, and fractions `n / d * 2 ^ k` for n and d in 1..32; a family
stops at `deadline` (ms) and says so. -/
def rbDense (deadline : Nat) : IO (Array String) := do
  let mut lines : Array String := #[]
  for f in FloatFmt.all do
    let name := if f == .f32 then "f32" else "f64"
    let elo : Int := if f == .f32 then -50 else -345
    let ehi : Int := if f == .f32 then 40 else 310
    let span := (ehi - elo + 1).toNat
    -- Decimals c * 10 ^ e, c in 1..999.
    let t0 ← IO.monoMsNow
    let mut t : RbTally := {}
    let mut stopped := false
    for i in [0:span] do
      if (← IO.monoMsNow) > deadline then
        stopped := true
        break
      let e : Int := elo + (i : Int)
      for c in [1:1000] do
        t := t.add f ((c + i) % 2 == 1) (Ratio.ofDecimal c e) fun _ => s!"{c}e{e}"
    lines := lines.push (rbLine s!"{name} c*10^e, c in 1..999, e in {elo}..{ehi}" t stopped ((← IO.monoMsNow) - t0))
    IO.println lines.back!
    (← IO.getStdout).flush
    -- Decimals of the long coefficients.
    let t1 ← IO.monoMsNow
    t := {}
    stopped := false
    for i in [0:span] do
      if (← IO.monoMsNow) > deadline then
        stopped := true
        break
      let e : Int := elo + (i : Int)
      for c in rbLongCoefficients do
        t := t.add f ((c + i) % 2 == 0) (Ratio.ofDecimal c e) fun _ => s!"{c}e{e}"
    lines := lines.push (rbLine s!"{name} long c*10^e, {rbLongCoefficients.length} c" t stopped ((← IO.monoMsNow) - t1))
    IO.println lines.back!
    (← IO.getStdout).flush
    -- Decimals near the ends of the ranges.
    let t2 ← IO.monoMsNow
    t := {}
    for (c, e) in rbNamed do
      for neg in [false, true] do
        t := t.add f neg (Ratio.ofDecimal c e) fun _ => s!"{c}e{e}"
    lines := lines.push (rbLine s!"{name} decimals near the range ends" t false ((← IO.monoMsNow) - t2))
    IO.println lines.back!
    (← IO.getStdout).flush
    -- Fractions n / d * 2 ^ k.
    let t3 ← IO.monoMsNow
    t := {}
    stopped := false
    for k in rbExponents f do
      if (← IO.monoMsNow) > deadline then
        stopped := true
        break
      for n in [1:33] do
        for d in [1:33] do
          let x : Ratio := if 0 ≤ k then ⟨n * pow2 k.toNat, d⟩ else ⟨n, d * pow2 (-k).toNat⟩
          t := t.add f ((n + d) % 2 == 0) x fun _ => s!"{n}/{d}*2^{k}"
    lines := lines.push (rbLine s!"{name} n/d*2^k, n and d in 1..32, {(rbExponents f).length} k" t stopped
      ((← IO.monoMsNow) - t3))
    IO.println lines.back!
    (← IO.getStdout).flush
  return lines

def main : IO UInt32 := do
  let startMs ← IO.monoMsNow
  let mut problems : Array String := #[]
  -- 1. The fences.
  let doc ← IO.FS.readFile "../spec/next/kernel-spec.md"
  match fenceProductions doc with
  | .error e => problems := problems.push s!"fences: the EBNF reader fails: {e}"
  | .ok ps =>
    let diffs := fenceDifferences ps
    for d in diffs do problems := problems.push s!"fences: {d}"
    IO.println s!"syntax: {ps.length} productions in the fences, {grammar.length} in the data, {diffs.length} differences"
  -- The worked example: the lines of `Example.lean` are the appendix's fence.
  let appendix := (← IO.FS.readFile "../spec/next/kernel-appendix.md").splitOn "\n"
  let fence := ((appendix.dropWhile (!·.startsWith "[EX-1]")).dropWhile (· != "```")).drop 1
    |>.takeWhile (· != "```")
  if fence != workedExampleLines then
    problems := problems.push "EX-1: the lines of Whitefoot/Example.lean are not the appendix's fence"
  -- 2. Strong LL(2).
  IO.println s!"syntax: {ntNames.length} nonterminals, {bnf.length} lowered rules, {grammarTerms.length} terminal predicates"
  if first2?.isNone then problems := problems.push "grammar: FIRST_2 does not settle"
  if follow2?.isNone then problems := problems.push "grammar: FOLLOW_2 does not settle"
  for (d, i, j) in conflicts do
    problems := problems.push s!"grammar: arms {i} and {j} of {d} share a SELECT_2 row"
  for r in bnf do
    for s in r.rhs do
      if let .n m := s then
        if !ntNames.contains m then problems := problems.push s!"grammar: {r.lhs} refers to {m}, which no production defines"
  IO.println s!"syntax: strongLL2 = {strongLL2}"
  -- 3. The cases.
  -- The cases whose draft verdict waits for the draft front end.
  let mut waiting : List (String × String) := []
  for line in (← IO.FS.readFile "Whitefoot/waiting.txt").splitOn "\n" do
    let ws := (line.splitOn " ").filter (· != "")
    if ws.isEmpty || (ws.headD "").startsWith "#" then continue
    match ws with
    | [id, rule] => waiting := waiting ++ [(id, rule)]
    | _ => problems := problems.push s!"waiting: not `CASE RULE`: {line}"
  let mut waitingSeen : List String := []
  let mut rbCases := 0
  let mut rbLits := 0
  let mut rbFailed : Array String := #[]
  match ← Overlay.load with
  | .error why => problems := problems.push s!"overlay: {why}"
  | .ok cases =>
    let mut compared := 0
    let mut uncompared : Array String := #[]
    let mut differences : Array String := #[]
    let mut byKind : Array (String × Nat × Nat) := #[]
    for c in cases do
      let id := c.id
      let source := c.source
      let mut expect := c.kind
      let mut rejections := c.rejections
      if let some rule := List.lookup id waiting then
        waitingSeen := id :: waitingSeen
        if rejections.any (·.contains rule) then
          problems := problems.push s!"waiting: the overlay of {id} already cites {rule}; remove its line"
        expect := "reject"
        rejections := [[rule]]
      let records ← caseRecords source
      let judged := judgeCase records
      let before := rbLits
      for (_, kind, bs) in records do
        for (s, e) in segments kind bs do
          match formSegment s ((bs.drop s).take (e - s)) with
          | .ok toks =>
            for tok in toks do
              if isFloatLiteral tok then
                rbLits := rbLits + 1
                let strong := match (literalShape? tok).bind floatValue? with
                  | some (f, neg, x) => rbCheck f neg x == (true, true)
                  | none => false
                if !checkRoundLiteral tok || !strong then
                  rbFailed := rbFailed.push s!"{id}: {tok.text}"
          | .error _ => pure ()
      if rbLits > before then rbCases := rbCases + 1
      compared := compared + 1
      if rejections.any (fun rs => rs.any contextRules.contains) && judged.units.isEmpty then
        uncompared := uncompared.push id
      let difference := compareCase expect rejections judged
      match difference with
      | some d => differences := differences.push s!"{id}: {d}"
      | none => pure ()
      let k := if expect == "reject" then
          (if rejections.all (fun rs => (rs.flatMap ruleOutcomes).contains .later) then "reject-later" else "reject-syntax")
        else expect
      let (seen, differs) := (byKind.find? (·.1 == k)).map (·.2) |>.getD (0, 0)
      let differs' := if difference.isSome then differs + 1 else differs
      byKind := (byKind.filter (·.1 != k)).push (k, seen + 1, differs')
    for d in differences do
      IO.println d
    for (k, seen, differs) in byKind do
      IO.println s!"syntax: {k}: {seen} cases, {differs} differ"
    IO.println (s!"syntax: {compared} cases judged, {differences.size} differ; {uncompared.size} cases pass the " ++
      s!"syntactic stages and wait for the context of parts L3 and L13 for {", ".intercalate contextRules}")
    for d in differences do problems := problems.push s!"case {d}"
    for (id, _) in waiting do
      if !waitingSeen.contains id then problems := problems.push s!"waiting: {id} is no case of the overlay"
    IO.println s!"syntax: {waitingSeen.length} cases compared with the rule the draft's text cites (Whitefoot/waiting.txt)"
  let caseLine := s!"rounding: conformance cases: {rbCases} cases with float literals, {rbLits} literals, " ++
    s!"{rbFailed.size} failing {rbFailed.toList.take 5}, at {((← IO.monoMsNow) - startMs) / 1000} s"
  IO.println caseLine
  (← IO.getStdout).flush
  let dense ← rbDense (startMs + 600000)
  problems := problems.push caseLine
  for l in dense do
    problems := problems.push l
  if problems.isEmpty then
    IO.println "syntax: no differences"
    return 0
  -- Piped standard output is buffered and standard error is not: flushing
  -- first keeps the problems last, where .github/proof-summary.pl reads.
  (← IO.getStdout).flush
  IO.eprintln s!"syntax: {problems.size} problems"
  for p in problems.toList.take 40 do
    IO.eprintln p
  return 1
