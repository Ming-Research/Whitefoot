import Std.Data.HashMap
import Whitefoot.ReadProgram.Reader

/-! Temporary probe of work W2435: times what the site derivation and the
reader's checks cost on one source. Never merged. -/

open Kernel Kernel.ReadProgram


namespace Kernel.Pruned
open Kernel.Der Kernel.ObligationProblem

def pruneRows (rows : List Der.Affine) : List Affine :=
  let m := rows.foldl (fun (m : Std.HashMap (List (Der.Atom × Int)) (Int × Int × Der.Affine)) r =>
    let g : Int := if r.coeffs.isEmpty then 1 else (r.gcdCoeffs : Int)
    let k : List (Der.Atom × Int) := r.coeffs.map fun (t : Der.Atom × Int) => ((t.1, Int.ediv t.2 g) : Der.Atom × Int)
    match m[k]? with
    | some (c, h, _) => if r.const * h > c * g then m.insert k (r.const, g, r) else m
    | none => m.insert k (r.const, g, r)) ∅
  m.toList.map fun e => e.2.2.2

/-- The atom whose elimination adds the fewest rows. -/
def cheapest (rows : List Der.Affine) : Option Atom :=
  let m := rows.foldl (fun (m : Std.HashMap Der.Atom (Int × Int)) r => r.coeffs.foldl (fun (m : Std.HashMap Der.Atom (Int × Int)) (t : Der.Atom × Int) =>
    let (p, n) := m.getD t.1 (0, 0)
    m.insert t.1 (if t.2 > 0 then (p + 1, n) else (p, n + 1))) m) ∅
  let all := m.toList.map fun (x, p, n) => (x, p * n - p - n)
  (all.foldl (fun (b : Option (Der.Atom × Int)) e => match b with
    | some b => if e.2 < b.2 then some e else some b
    | none => some e) none).map (·.1)

partial def fmP (rows : List Der.Affine) : Bool :=
  if rows.any (fun r => r.coeffs.isEmpty && decide (r.const > 0)) then true
  else match cheapest rows with
    | none => false
    | some x => fmP (pruneRows (elimRowsHashed x rows))

partial def trailP (rows : List Der.Affine) (acc : List Nat) : List Nat :=
  if rows.any (fun r => r.coeffs.isEmpty && decide (r.const > 0)) then acc.reverse
  else match cheapest rows with
    | none => acc.reverse
    | some x => let next := pruneRows (elimRowsHashed x rows); trailP next (next.length :: acc)

/-- The row counts of `fmElim` in its own order, up to the first step of more pairs than `cap`. -/
partial def trailN (cap : Nat) (vars : List Der.Atom) (rows : List Der.Affine) (acc : List Nat) : List Nat × Bool :=
  if rows.any (fun r => r.coeffs.isEmpty && decide (r.const > 0)) then (acc.reverse, false)
  else match vars with
    | [] => (acc.reverse, false)
    | x :: rest =>
      let p := (rows.filter fun r => decide (r.coeff x > 0)).length
      let n := (rows.filter fun r => decide (r.coeff x < 0)).length
      if p * n > cap then ((p * n :: acc).reverse, true)
      else let next := elimRowsHashed x rows; trailN cap rest next (next.length :: acc)

def rowsFor (σ : RelSetting) (fs : List Rel) : Option (List Der.Affine) :=
  let ls := relLits σ fs
  (solve TheoryChoice.first [] ls).map fun sol => ls.filterMap fun l => match l with
    | .le e => some (strictRow sol ls e)
    | _ => none

def theoryP (ch : TheoryChoice) (reads : List Der.Read) (ls : List Der.Lit) : Bool :=
  match solve ch reads ls with
  | none => true
  | some sol =>
    exclClash sol ls || domClash sol ls || sameClash sol ls ||
    ls.any (fun l => match l with
      | .ne e => sol.apply e == 0
      | .excl e s => (sol.apply e).isConst && s.contains (sol.apply e).const
      | .inSet e s => (sol.apply e).isConst && !s.contains (sol.apply e).const
      | _ => false) ||
    fmP (ls.filterMap (fun l => match l with
      | .le e => some (strictRow sol ls e)
      | _ => none))

def contraP (σ : RelSetting) (fs : List Rel) : Bool := theoryP TheoryChoice.first [] (relLits σ fs)

def supP (σ : RelSetting) (fs : List Rel) (F : Term) : Option Int :=
  match Term.lin σ F with
  | none => none
  | some l =>
    let T := ObligationProblem.tableOf σ (ObligationProblem.membersOf fs)
    if (leaves F).all fun t => T.ints.any (·.beq t) then
      let ls := fs.flatMap (Rel.asBounds σ)
      let test := fun c => contraP σ (atLeastNext F c :: fs)
      let a := formEnd ls false l - 1
      let b := formEnd ls true l
      if !test a && test b && decide (a < b) then search test 1024 a b else none
    else none

def inputSup (σ : StateSetting) (st : State σ) (i : Nat) (bs : List Bounded) (f : Form) : Option Int :=
  let m := bs.filterMap fun b => (b.ends.lookup i).map fun e => (b.v, st.termOf e)
  let Fi := (Lin.rename m f.F).toTerm
  let (names, facts) := connected (st.plainRelsWhere (fun g => g.source != FactSource.join) ++ f.sources)
    (st.plainRelsWhere fun g => g.source == FactSource.join) Fi.names
  supP σ.toRelSetting (facts ++ rangeRels σ st names) Fi

def greatestSup (σ : StateSetting) (inputs : List (Nat × State σ)) (bs : List Bounded) (f : Form) :
    Option Int :=
  match (inputs.map fun (i, s) => inputSup σ s i bs f).mapM id with
  | some (c :: cs) => some (cs.foldl max c)
  | _ => none

def joinBounds (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (Nat × State σ))
    (bs : List Bounded) (barred : List String) (st : State σ) : State σ :=
  let forms := joinForms σ fork inputs bs barred
  let atMost := fun (f : Form) (c : Int) => Rel.cmp .le f.F.toTerm (.lit 128 true c)
  let bounded : Form → Option Int × Option Int := fun f =>
    match greatestSup σ inputs bs f with
    | some c => (recordedBound σ st f.F c, if f.state && decide (c ≤ f.const) then some c else none)
    | none => (none, none)
  let others := (forms.filter (!·.state)).map fun f => (f, (bounded f).1, (none : Option Int))
  let recorded := fun (l : Lin) => (others.find? fun (g, _, _) => g.F.sameAtoms l).bind (·.2.1)
  let joinedOnly := fun (f : Form) => f.F.terms.all fun (t, _) => bs.any fun b => t.beq (.name b.v)
  let states : List (Form × Option Int × Option Int) := (forms.filter (·.state)).map fun f =>
    match margin bs recorded f with
    | some m =>
      if m ≤ 0 then (f, (if joinedOnly f then recordedBound σ st f.F (f.const + m) else none), some f.const)
      else (f, bounded f)
    | none => (f, bounded f)
  (states ++ others).zipIdx.foldl (fun (st : State σ) ((f, c, k), n) =>
    let st := match c with
      | some c => st.addFact s!"{j} bound {n}" [] (.rel (atMost f c)) .join
      | none => st
    match k with
    | some k => st.carry s!"{j} carries {n}" (atMost f k)
    | none => st) st

def basisContradictory (σ : StateSetting) (st : State σ) : Bool :=
  contraP σ.toRelSetting (.cmp .gt (.lit 128 true 1) (.lit 128 true 0) :: st.plainRels)

def joinRemaining (σ : StateSetting) (inputs : List (State σ)) : List (Nat × State σ) :=
  (joinInputs inputs).filter fun (_, st) => !basisContradictory σ st

def liveInputs (σ : StateSetting) (inputs : List (State σ)) : List (Nat × State σ) :=
  if (joinRemaining σ inputs).isEmpty then joinInputs inputs else joinRemaining σ inputs

def joinWhole (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (State σ)) : State σ :=
  match liveInputs σ inputs with
  | [] => fork
  | (_, first) :: _ =>
    let remaining := joinRemaining σ inputs
    let joined := joinedRoots (liveInputs σ inputs) first
    let placed := joinPlaces j fork remaining (declaredOrder first joined)
      (joinVersions j inputs joined (joinBase j fork inputs remaining (liveInputs σ inputs) first))
    if remaining.isEmpty then placed.1 else joinBounds σ j fork remaining placed.2.1 placed.2.2 placed.1

def partSup (σ : StateSetting) (st : State σ) (ends : List (String × String)) (f : PartForm) : Option Int :=
  if f.F.terms.all fun p =>
      (p.1.partOf.bind fun v => ends.find? (·.2 == v)).isSome ||
        p.1.names.all (fun y => st.isVal y || ((σ.constant y).isSome && !st.has y)) then
    let Fi := (Lin.mapAtoms (partPassed st ends) f.F).toTerm
    let route := f.route.bind fun (v, variant) => (ends.find? (·.2 == v)).map fun p => (p.1, variant)
    let rels := fun (keep : Fact → Bool) =>
      (st.facts.filter fun g => g.cond.isEmpty && (g.route.isNone || g.route == route) && keep g).filterMap fun g =>
        match g.stated with
        | .rel r => some r
        | _ => none
    let near := connected (rels fun g => g.source != FactSource.join)
      (rels fun g => g.source == FactSource.join) Fi.names
    supP σ.toRelSetting (near.2 ++ rangeRels σ st (near.1.filter st.isVal)) Fi
  else none

def partBound (σ : StateSetting) (T : State σ) (inputs : List (State σ × List (String × String))) (f : PartForm) :
    Option Int :=
  match ((inputs.filter fun s => partInput s.1 s.2 f).map fun s => partSup σ s.1 s.2 f).mapM id with
  | some (c :: cs) =>
    let c := cs.foldl max c
    match partTop σ T f.F with
    | some top => if c < top then some c else none
    | none => some c
  | _ => none

def verBounds (σ : StateSetting) (fork : State σ) (remaining : List (Nat × State σ)) (ver : JoinedVer σ)
    (placed : State σ × List (PartKey × String)) : List (PartForm × Int) :=
  let whole := placed.2.filterMap fun p => if p.1.2.isSome then some p.2 else none
  let inputs := verInputs remaining ver placed
  (if σ.isInteger ver.2.2 then []
    else oncePart (inputs.flatMap fun s => partForms σ fork s.1 (placedBounds ver placed.2) s.2 whole)).filterMap fun f =>
    (partBound σ placed.1 inputs f).map fun c => (f, c)

def verParts (σ : StateSetting) (fork : State σ) (remaining : List (Nat × State σ)) (st : State σ)
    (ver : JoinedVer σ) : State σ :=
  if (verBounds σ fork remaining ver (verPlaced remaining st ver)).isEmpty then st
  else (verBounds σ fork remaining ver (verPlaced remaining st ver)).zipIdx.foldl (addPart ver.1)
    (verPlaced remaining st ver).1

def join (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (State σ)) : State σ :=
  (joinedVers j (joinWhole σ j fork inputs)).foldl (verParts σ fork (joinRemaining σ inputs))
    (joinWhole σ j fork inputs)

end Kernel.Pruned

namespace Probe

def bytesAt (p : System.FilePath) : IO Bytes := do
  return (← IO.FS.readBinFile p).toList.map (·.toNat)

def std : Modules.DirId := ["<std>"]

partial def walk (root : System.FilePath) (pre : Modules.DirId) :
    IO (List Modules.DirId × List (Modules.FileId × Bytes)) := do
  let mut dirs : List Modules.DirId := [pre]
  let mut files : List (Modules.FileId × Bytes) := []
  for e in (← root.readDir).qsort (fun a b => a.fileName < b.fileName) do
    if ← e.path.isDir then
      let (d, f) ← walk e.path (pre ++ [e.fileName])
      dirs := dirs ++ d
      files := files ++ f
    else files := files ++ [((pre, e.fileName), ← bytesAt e.path)]
  return (dirs, files)

def program (path : System.FilePath) : IO SourceProgram := do
  let (sd, sf) ← walk "../lib/std" std
  let sf := sf.filter fun x => x.1.2 == "modules.wfg" || x.1.2 == "module.wfm"
  let kind := fun (x : Modules.FileId × Bytes) =>
    (x.1, (if x.1.2 == "modules.wfg" then RecordKind.graph else .source), x.2)
  if ← path.isDir then
    let (d, f) ← walk path []
    return { host := { dirs := d ++ sd, files := (f ++ sf).map (·.1) }, stdRoot := std, main := .graph [],
             records := (f ++ sf).map kind }
  let text ← bytesAt path
  let uses := (((← IO.FS.readFile path).splitOn "std::").length != 1)
  let main : Modules.FileId := ([], "main.wf")
  let sd := if uses then sd else []
  let sf := if uses then sf else []
  return { host := { dirs := [] :: sd, files := main :: sf.map (·.1) }, stdRoot := std, main := .bundle [main],
           records := (main, .source, text) :: sf.map kind }

def say (s : String) : IO Unit := do
  let o ← IO.getStdout
  o.putStrLn s
  o.flush

/-- Evaluate now, and give the milliseconds it took. -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t ← IO.monoMsNow
  let r ← (IO.lazyPure f : IO α)
  return (r, (← IO.monoMsNow) - t)

structure Tally where
  calls : Nat := 0
  fast : Nat := 0
  repeated : Nat := 0
  firstMs : Nat := 0
  repeatedMs : Nat := 0
  soloMs : Nat := 0
  statesMs : Nat := 0
  judgeMs : Nat := 0
  payloadMs : Nat := 0
  gapsMs : Nat := 0
  viewMs : Nat := 0
  permitMs : Nat := 0
  refusedFirst : Nat := 0
  deriving Repr

abbrev Seen := List ((String × List SoloMember) × (Bool × Nat))

variable (tally : IO.Ref Tally) (seen : IO.Ref Seen)

def kind {σ : StateSetting} : Into σ SPt → String
  | .entry _ => "entry" | .step .. => "step" | .join _ _ xs => s!"join{xs.length}" | .header .. => "header"
  | .continuation .. => "continuation" | .invariant .. => "invariant"

def states {src : Source} (c : SrcCode (siteStateSetting src)) (derives : SiteState src → Obligation → Bool) :
    IO (List (SPt × SiteState src)) := do
  let mut acc : List (SPt × SiteState src) := []
  let mut byKind : List (String × Nat × Nat) := []
  for p in c.order do
    let now := acc
    let into := SymCode.into c p
    let size : SPt → Nat := fun q => match now.lookup q with
      | some (st : SiteState src) => st.facts.length
      | none => 0
    if let .join _ f ins := into then
      say s!"    join {p.pos}/{p.phase} of {ins.length}: facts {size f} then {ins.map fun x => (size x.1, x.2.length)}"
    let (r, ms) ← timed fun _ => siteTransfer derives (fun q => now.lookup q) into
    let k := kind into
    if ms > 400 then say s!"    {p.pos}/{p.phase}{p.tag} {k} {ms} ms"
    let old := (byKind.lookup k).getD (0, 0)
    byKind := (k, old.1 + 1, old.2 + ms) :: byKind.filter (·.1 != k)
    if let some st := r then
      if ms > 1500 then
        say s!"    slow point {p.pos} phase {p.phase} {k}: {ms} ms, facts {st.facts.length}, nodes {st.nodes.length}, names {st.names.length}"
      acc := (p, st) :: acc
  say s!"    states {acc.length} of {c.order.length}, by kind {byKind}"
  return acc

def slow (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember) (m : SoloMember) : IO Bool := do
  let (_, base) ← timed fun _ => (siteSym prm src f).order.length
  say s!"   whole function's code {base} ms"
  let (c, a) ← timed fun _ => soloCode prm src f path
  let (n, a') ← timed fun _ => c.order.length + c.table.length
  let derives := siteDerivationFor src c
  let t0 ← IO.monoMsNow
  let sts ← states c derives
  let b := (← IO.monoMsNow) - t0
  let sp := siteStateParams src prm
  let mine := m.holds f.name
  let (j, d) ← timed fun _ => ((siteEdges c sts).flatMap fun (p, st, acts) =>
    if mine p then refusedAt p (siteFaults sp derives st acts) else []).length
  let (y, e) ← timed fun _ => ((payloadRejections c derives).filter fun x => mine x.point).length
  let (g, h) ← timed fun _ => (m.gaps prm src f c sts).length + (m.refusedHeaders prm src f c).length
  let (o, i) ← timed fun _ => ((c.owedCalls.filter fun x => mine x.1).filter fun (p, before, info) =>
      (callRejection derives ((sts.lookup p).map fun st => siteActs st before) [] info).isSome).length
  let u := m.unreadConstruction prm src f
  say s!"  slow path {repr path}: code {a + a'} ({n}), states {b}, judge {d}, payload {e}, gaps {h}, calls {i} ms; judged {j} {y} {g} {o} {u}"
  tally.modify fun t => { t with soloMs := t.soloMs + a + a', statesMs := t.statesMs + b, judgeMs := t.judgeMs + d + i, payloadMs := t.payloadMs + e, gapsMs := t.gapsMs + h }
  return j == 0 && y == 0 && g == 0 && o == 0 && !u

def provedIn (c : MemberCtx) : IO Bool := do
  tally.modify fun t => { t with calls := t.calls + 1 }
  let d := SiteTypes.read c.src
  let ((ready, quick), _) ← timed fun _ => (d.ready c.f.name, d.signatures.isEmpty && c.owesNothing)
  if !ready || quick then
    tally.modify fun t => { t with fast := t.fast + 1 }
    return ready
  let path := c.outer ++ [c.member]
  match (← seen.get).lookup (c.f.name, path) with
  | some (r, ms) =>
    tally.modify fun t => { t with repeated := t.repeated + 1, repeatedMs := t.repeatedMs + ms }
    return r
  | none =>
    let t0 ← IO.monoMsNow
    let r ← slow tally c.prm c.src c.f path c.member
    let ms := (← IO.monoMsNow) - t0
    seen.modify ((((c.f.name, path), (r, ms))) :: ·)
    tally.modify fun t => { t with firstMs := t.firstMs + ms }
    say s!"  first {c.f.name} {repr path}: {ms} ms proved {r}; {repr (← tally.get)}"
    return r

/-- `sitePermitted`, the views first and the obligations only of a site they permit. -/
def permittedIn (lazy : Bool) (prm : RowParams) (src : Source) (s : SourceSite) : IO Bool := do
  let some f := src.fn? s.fn | return false
  let (cells, a) ← timed fun _ => s.cells prm src
  let roots := cells.map (·.root)
  let mut views : List (Member SitePlace) := []
  let mut ctxs : List MemberCtx := []
  let t0 ← IO.monoMsNow
  for m in s.solo do
    let c := MemberCtx.of prm src f s.outer m roots s.inner
    let bad := match m with
      | .statement _ p => match posInfo f p with
        | none => true
        | some pi => (partMove? pi.scope pi.stmt).isSome || (c.bindsReference || pi.stmt.prod == "invariant_stmt")
      | .iteration _ => c.bindsReference
    if bad then return false
    let (v, _) ← timed fun _ => c.view
    views := views ++ [v]
    ctxs := ctxs ++ [c]
  let b := (← IO.monoMsNow) - t0
  tally.modify fun t => { t with viewMs := t.viewMs + a + b }
  let judge := fun (ms : List (Member SitePlace × Bool)) => ms.all (fun x => !x.1.mayWait && !x.1.leaves) &&
      (s.view src (ms.map (·.1))).any fun v =>
        let J := judgesOf prm src ms (s.loops src)
        v.permits J && ((s.cells prm src).zipIdx.all fun (x, i) => v.acc J i == some x.how.told)
  say s!"  views of {repr s.first} x{s.count}: {b} ms, accesses {views.map (·.accesses.length)}"
  let (may, d) ← timed fun _ => judge (views.map (·, true))
  tally.modify fun t => { t with permitMs := t.permitMs + d }
  if d > 1000 then say s!"  views' permission of {repr s.first} x{s.count}: {d} ms, {may}"
  if !may then
    tally.modify fun t => { t with refusedFirst := t.refusedFirst + 1 }
    if lazy then return false
  let mut proved : List Bool := []
  for c in ctxs do proved := proved ++ [← provedIn tally seen c]
  let (r, e) ← timed fun _ => judge (views.zip proved) && s.certificatesHold prm src
  tally.modify fun t => { t with permitMs := t.permitMs + e }
  return r

def fitsIn (permitted : SourceSite → IO Bool) (granted : List SourceSite) (s : SourceSite) : IO Bool := do
  if !(← permitted s) then return false
  for g in granted do
    if g.around s then if !(← permitted (g.holding s)) then return false
  return true

partial def sitesBelow (permitted : SourceSite → IO Bool) (prm : RowParams) (src : Source) (f : SourceFn) (granted : List SourceSite)
    (outer : List SoloMember) (b : SPos) : IO (List SourceSite) := do
  let some ss := blockAt f.body b | return granted
  let len := ss.length
  let mut granted := granted
  let mut i := 0
  while i < len do
    let mut best := 1
    let mut go := true
    while go do
      let s : SourceSite := { fn := f.name, first := b ++ [i], count := best + 1, outer }
      if best + 1 ≤ len - i && s.direct src && (following f.body (b ++ [i + best])).isSome then
        if ← fitsIn permitted granted s then best := best + 1 else go := false
      else go := false
    if 2 ≤ best then
      granted := grant granted { fn := f.name, first := b ++ [i], count := best, outer }
      i := i + best
    else i := i + 1
  for n in List.range len do
    let p := b ++ [n]
    let mut out := outer
    if let some r := granted.find? fun s => s.form == .run && s.positions.contains p then
      out := out ++ [.statement r.first p]
    if let some pi := posInfo f p then
      let site : SourceSite := { fn := f.name, first := p, form := loopForm pi.stmt, outer := out }
      if pi.stmt.prod == "for_stmt" && (enterWith f.body p 0).isSome &&
          ((siteBindings src f prm).lookup (loopBinder pi.stmt p)).any (·.isInt 64 false) then
        if ← fitsIn permitted granted site then
          granted := grant granted site
          out := out ++ [.iteration p]
    for k in List.range (((stmtAt f.body p).map fun s => (blocksOf s).length).getD 0) do
      granted ← sitesBelow permitted prm src f granted out (p ++ [k])
  return granted

def siteList (tally : IO.Ref Tally) (seen : IO.Ref Seen) (lazy : Bool) (prm : RowParams) (src : Source) :
    IO (List SourceSite) := do
  let mut out : List SourceSite := []
  for f in src.fns.filterMap fun f => src.fn? f.name do
    let t0 ← IO.monoMsNow
    out := out ++ (← sitesBelow (permittedIn tally seen lazy prm src) prm src f [] [] [])
    say s!" function {f.name}: {(← IO.monoMsNow) - t0} ms"
  return out

def actsOn {src : Source} (st : SiteState src) (acts : List (Act (siteStateSetting src))) : SiteState src := siteActs st acts

def study {src : Source} (j : String) (fork : SiteState src) (inputs : List (SiteState src)) : IO Unit := do
  let σ := siteStateSetting src
  let (remaining, t) ← timed fun _ => Kernel.Pruned.joinRemaining σ inputs
  let live := Kernel.Pruned.liveInputs σ inputs
  let some (_, first) := live.head? | return
  let joined := joinedRoots live first
  let placed := joinPlaces j fork remaining (declaredOrder first joined)
    (joinVersions j inputs joined (joinBase j fork inputs remaining live first))
  let bs := placed.2.1
  let forms := joinForms σ fork remaining bs placed.2.2
  say s!"     inputs {inputs.length} remaining {remaining.length} ({t} ms), places {bs.length}, forms {forms.length}, state forms {(forms.filter (·.state)).length}"
  let mut over := 0
  let mut most := 0
  let mut mostP := 0
  for (f, n) in forms.zipIdx do
    for (i, st) in remaining do
      let m := bs.filterMap fun b => (b.ends.lookup i).map fun e => (b.v, st.termOf e)
      let Fi := (Lin.rename m f.F).toTerm
      let (names, facts) := connected (st.plainRelsWhere (fun g => g.source != FactSource.join) ++ f.sources)
        (st.plainRelsWhere fun g => g.source == FactSource.join) Fi.names
      let all := facts ++ rangeRels σ st names
      let top := match Term.lin σ.toRelSetting Fi with
        | some l => ObligationProblem.formEnd (all.flatMap (Rel.asBounds σ.toRelSetting)) true l
        | none => 0
      match Kernel.Pruned.rowsFor σ.toRelSetting (atLeastNext Fi top :: all) with
      | none => pure ()
      | some rows =>
        let vars := Kernel.Der.dedup (Kernel.Der.atomsOfAll rows)
        let (sizes, cut) := Kernel.Pruned.trailN 400000 vars rows []
        let (small, ms) ← timed fun _ => Kernel.Pruned.trailP rows []
        let big := sizes.foldl max 0
        most := max most big
        mostP := max mostP (small.foldl max 0)
        if cut then
          over := over + 1
          if over ≤ 8 then say s!"     form {n} of {f.F.terms.length} terms, input {i}: {all.length} facts, {rows.length} rows, {vars.length} atoms; as now {sizes} over 400000 pairs; pruned {small} in {ms} ms"
  say s!"     over the cap {over}, most rows as now {most}, pruned {mostP}"

def sameFacts {σ : StateSetting} (a b : State σ) : Bool :=
  a.facts.length == b.facts.length && (a.facts.zip b.facts).all fun x => x.1.same x.2

def joins (both : Bool) (src : Source) (prm : RowParams) (f : SourceFn) : IO Unit := do
  let (c, t) ← timed fun _ => siteSym prm src f
  say s!" function {f.name}: {c.order.length} points, code {t} ms"
  let derives := siteDerivationFor src c
  let mut acc : List (SPt × SiteState src) := []
  for p in c.order do
    let now := acc
    let into := SymCode.into c p
    let mut r : Option (SiteState src) := none
    if let .join j q ins := into then
      let inputs := ins.mapM fun (x, acts) => (now.lookup x).map fun st => actsOn st acts
      if let (some fork, some inputs) := (now.lookup q, inputs) then
        say s!"  join {p.pos}/{p.phase}: facts {fork.facts.length} then {inputs.map (·.facts.length)}"
        if !both then study j fork inputs
        let (r', ms) ← timed fun _ => State.readMeasures (Kernel.Pruned.join (siteStateSetting src) j fork inputs)
        r := some r'
        say s!"   pruned join {ms} ms, facts {r'.facts.length}"
        if both then
          let (l, ms) ← timed fun _ => siteTransfer derives (fun q => now.lookup q) into
          say s!"   join as now {ms} ms, same facts {l.any fun l => sameFacts l r'}"
    else
      let (r', ms) ← timed fun _ => siteTransfer derives (fun q => now.lookup q) into
      r := r'
      if ms > 1000 then say s!"  {p.pos}/{p.phase} {kind into}: {ms} ms"
    if let some st := r then acc := (p, st) :: acc
  say s!" states {acc.length} of {c.order.length}"
  if both then return
  let sp := siteStateParams src prm
  for (p, st, acts) in siteEdges c acc do
    let (n, ms) ← timed fun _ => (refusedAt p (siteFaults sp derives st acts)).length
    if ms > 1000 || n != 0 then say s!"  edge {p.pos}/{p.phase}: {n} refused in {ms} ms"

def onceParams (src : Source) (prm : RowParams) (d : SiteTypes) (own : String) (b : List (String × MT)) :
    SourceStateParams (siteStateSetting src) :=
  let named := fun (scope : List (String × String)) (x : String) => (scope.lookup x).bind fun r => b.lookup r
  { siteStateParams src prm with
    exprTy := fun f pos e =>
      if f.name == own then d.expr prm src f.name ((scopeAt f pos).filterMap fun (n, r) => (b.lookup r).map (n, ·)) e
      else d.exprAt prm src f pos e
    stateOf := d.stateOf
    headerInvariants := fun f q => match stmtAt f.body q with
      | some s => (s.stmt.kids.filter (·.prod == "header_invariant")).filterMap fun n =>
          (RelRead.headerInvariant n).map (·.measures (siteRelSetting src) (named (headerScope f q s)))
      | none => []
    localInvariant := fun f q => (stmtAt f.body q).bind fun s =>
      if s.stmt.prod == "invariant_stmt" then
        (RelRead.localInvariant s.stmt).map (·.measures (siteRelSetting src) (named (scopeAt f q)))
      else none }

def types (src : Source) (prm : RowParams) : IO Unit := do
  let d := SiteTypes.read src
  let sp := siteStateParams src prm
  for f in src.fns.filterMap fun f => src.fn? f.name do
    let b := d.bindings src f prm
    let once := onceParams src prm d f.name b
    let (n, dec) ← timed fun _ => (sp.declared f.name).isSome
    let (_, rdy) ← timed fun _ => d.ready f.name
    let (_, ctr) ← timed fun _ => (siteContract d src f.name).isSome
    let (_, ent) ← timed fun _ => (sp.entry f).isSome
    let table := src.fns.map fun g => (g.name, Thunk.mk fun _ => sp.declared g.name)
    let memo := { once with declared := fun n => match table.lookup n with
      | some t => t.get
      | none => sp.declared n }
    say s!" function {f.name}: {(fnPositions f).length} statements; declared {dec} ms ({n}), ready {rdy}, contract {ctr}, entry {ent}"
    let edges := fun (q : SourceStateParams (siteStateSetting src)) => timed fun _ => let e := fnEdges prm q src f; (e.1.length, e.2.length)
    let (e, now) ← edges sp
    let (_, o) ← edges once
    let (e', m) ← edges memo
    say s!"  edges {e}: as now {now} ms, types once {o} ms, declared once too {m} ms, same {e == e'}"
    let code := fun (q : SourceStateParams (siteStateSetting src)) => timed fun _ => let c := settledFn prm q src (stepBound f) f; (topo c.table, c.table.length)
    let (c, cn) ← code sp
    let (c', cm) ← code memo
    say s!"  code as now {cn} ms, declared once {cm} ms, same points {c.1 == c'.1 && c.2 == c'.2}"
    let mut slow : List (Nat × String) := []
    for pos in fnPositions f do
      for phase in stmtPhases f pos do
        let pt : SourcePt := { fn := f.name, pos, phase }
        let (k, ms) ← timed fun _ => (symEdgesOf prm memo src f pt).length
        slow := (ms, s!"{pos}.{phase}:{k}") :: slow
    let top := ((slow.toArray.qsort fun a b => a.1 > b.1).toList.take 8)
    say s!"  points {slow.length}, with declared once {(slow.map (·.1)).sum} ms, slowest {top}"
    let mut parts : List (String × Nat) := []
    let some pos := (fnPositions f).head? | continue
    let some s0 := stmtAt f.body pos | continue
    let st := s0.stmt
    let pt : SourcePt := { fn := f.name, pos, phase := 0 }
    for (name, g) in ([("exprTy", fun _ => (rowExprs st).map fun e => (memo.exprTy f pos e).isSome),
        ("taken", fun _ => [(takenNames prm src f.name st pos).length == 0]),
        ("leavesVia", fun _ => [(leavesVia prm f st pt (takenAt prm src f.name f.body st pos 0)).isSome]),
        ("listStage", fun _ => [(listStage? prm src f.name st 0).isSome]),
        ("declaredCall", fun _ => (rowExprs st).map fun e => (declaredCall? prm memo src f.name e).isSome),
        ("objectOf", fun _ => (rowExprs st).map fun e => (objectOf prm src e).isSome),
        ("instanceOf", fun _ => (rowExprs st).map fun e => (instanceOf? prm src f.name none e).isSome),
        ("callOf", fun _ => (rowExprs st).map fun e => (callOf prm src e).isSome),
        ("scopeAt", fun _ => [(scopeAt f pos).length == 0]),
        ("released", fun _ => [(releasedRoots prm pt (returnScope posInfo f st pos 0 [])).length == 0]),
        ("partMove", fun _ => [(partMove? (scopeAt f pos) st).isSome])] : List (String × (Unit → List Bool))) do
      let (_, ms) ← timed g
      parts := parts ++ [(name, ms)]
    say s!"  at the first statement {parts}"

def shared (g : ReadProgram.Given) (std : Modules.DirId) (r : Parallel) : Reader where
  readable p := decide (p.stdRoot = std) && (r.unread.isEmpty && r.memberFailures.isSome &&
    certificatesRead r.built r.outer r.code.base.params && (r.declarationsFit && r.referencesFit)) &&
    hostRecords p && selectedComposition g p
  invariantFailures _ := r.built.invariantFailures ++ (r.memberFailures.getD []) ++ r.contractFailures
  source _ := r.code.base.source
  params _ := r.code.base.params
  sites _ := r.code.sites
  modules := typedProgram g
  moduleParams := g.modules
  fuel _ := g.fuel
  select := selectReport
  judgments := chapter6Judgments g.modules g.types
  Request := L3.NominalDemand
  instances := checks g
  suppliedDecl := suppliedByBuild std
  typing _ := r.typing
  OverlapPlace := SitePlace
  judges _ := r.judges
  views _ := r.views
  certified _ := r.certified
  setting _ := r.input.chapterSetting
  stateParams _ := r.params
  derives _ := r.derive
  history _ := ValidityDigest.ofTrace
  BodyTy := Ty
  bodyTyEq := Ty.decEq
  cells _ := r.calls.cells
  bodies _ := r.calls.points.bodies.prog
  ownType _ := MT.ownedTy?
  answers _ := r.proves
  bodyTypes _ := r.built.typeSys
  Clause := RelClause
  clauseReads := inferInstanceAs (ContractReads RelClause)
  functions _ := r.calls.functions
  nodeStates _ := r.calls.nodeStates
  layout _ := r.calls.points.layout r.built r.outer
  declaration _ := declarationOf? r.built r.outer r.input.chapterSetting some
  hostArguments _ := r.hostRoots
  inputTy _ := r.inputType

def isAccept : Modules.Verdict → Bool
  | .accept => true
  | _ => false

def moduleWhy : Modules.Verdict → String
  | .accept => "accept"
  | .reject r => s!"{r.rule} {r.payload}"
  | .input why => s!"input {why}"
  | .unfinished => "unfinished"

def faultName : SiteFault → String
  | .noState => "no state" | .unread w => s!"unread {w}" | .operation _ => "operation" | .obligation _ => "obligation"
  | .unformed f => s!"unformed {f.form}" | .shadowing n => s!"shadowing {n}" | .repeated n => s!"repeated {n}"

def failName {T : Type} : L6Fail T → String
  | .fn1 _ => "FN-1" | .fn11 _ => "FN-11" | .fn10 n _ => s!"FN-10 at {n}" | .wait1 n _ => s!"WAIT-1 at {n}"
  | .eff1 _ => "EFF-1" | .eff2 _ => "EFF-2" | .eff5 n _ => s!"EFF-5 at {n}" | .err2 n _ => s!"ERR-2 at {n}"
  | .err3 n _ => s!"ERR-3 at {n}" | .unresolved n c => s!"unresolved {c} at {n}"

def headersPass {σ : StateSetting} (c : SrcCode σ) (derives : State σ → Obligation → Bool) : Bool :=
  c.table.all fun x =>
    match x.2 with
    | .header e eacts h =>
      match stateAt c derives e with
      | some est => (headerRejection derives h (est.applyAll eacts)
          ((SymCode.nextInputs c x.1).filterMap fun (p, acts) =>
            (stateAt c derives p).map (·.applyAll acts))).isNone
      | none => true
    | _ => true

def recordHolds (r : Modules.FileId × RecordKind × Bytes) : Bool :=
  match judgeRecord r.2.1 r.2.2 with
  | .derived tree _ => canonical tree r.2.2 && (giveFailures tree).isEmpty
  | _ => false

def checkParts (g : ReadProgram.Given) (p : SourceProgram) (r : Parallel) (a : Reader) (c : SrcCode (a.setting p))
    (st : List (SPt × State (a.setting p))) : List (String × (Unit → Bool)) :=
  letI := a.bodyTypes p
  [
    ("memberFailures", fun _ => r.memberFailures.isSome),
    ("certificatesRead", fun _ => certificatesRead r.built r.outer r.code.base.params),
    ("declarationsFit", fun _ => r.declarationsFit), ("referencesFit", fun _ => r.referencesFit),
    ("hostRecords", fun _ => hostRecords p), ("composition", fun _ => selectedComposition g p),
    ("binds", fun _ => p.binds), ("records", fun _ => p.records.all recordHolds),
    ("invariants", fun _ => (a.invariantFailures p).isEmpty),
    ("modules", fun _ => isAccept (Modules.check a.moduleParams (a.fuel p) a.select a.judgments a.instances a.suppliedDecl (a.modules p))),
    ("ownership", fun _ => accepted (a.cells p) (a.answers p) (a.bodies p)),
    ("functions", fun _ => (a.functions p).all fun f => (fnCheck (a.functions p) (a.nodeStates p f.name) f).isNone),
    ("flow", fun _ => (incompleteFlow (a.params p) (a.source p) c st).isEmpty),
    ("missingCalls", fun _ => (missingCalls (a.params p) (a.stateParams p) (a.source p) c).isEmpty),
    ("unformed", fun _ => (unformedCalls c st).isEmpty && (unformedSteps c (a.derives p) st).isEmpty),
    ("headers", fun _ => headersPass c (a.derives p)),
    ("calls", fun _ => (callRejections c (a.derives p)).isEmpty),
    ("states", fun _ => (stateRejections (a.stateParams p) (a.source p) c (a.derives p)).isEmpty),
    ("contexts", fun _ => (sourceRejections (a.params p) (a.source p) (a.typing p)).isEmpty),
    ("certificates", fun _ => (a.certified p).all fun l => ((a.judges p).certificate l).isNone)]

def short (s : String) : String := String.ofList ((s.toList.filter (· != '\n')).take 700)

def reasons (g : ReadProgram.Given) (p : SourceProgram) (r : Parallel) (a : Reader) (c : SrcCode (a.setting p)) :
    List (String × (Unit → String)) :=
  letI := a.bodyTypes p
  [("ownership", fun _ => s!"{(checkOwnership (a.cells p) (a.answers p) (a.bodies p)).map fun x => (x.rule, x.node, x.payload)}"),
   ("headers", fun _ => s!"{c.table.filterMap fun x => match x.2 with
      | .header e eacts h => match stateAt c (a.derives p) e with
        | some est => if (headerRejection (a.derives p) h (est.applyAll eacts)
            ((SymCode.nextInputs c x.1).filterMap fun (q, acts) =>
              (stateAt c (a.derives p) q).map (·.applyAll acts))).isNone then none else some x.1.pos
        | none => none
      | _ => none}"),
   ("invariants", fun _ => s!"{(a.invariantFailures p).map fun f => (f.condition, f.form)}"),
   ("modules", fun _ => moduleWhy (Modules.check a.moduleParams (a.fuel p) a.select a.judgments a.instances a.suppliedDecl (a.modules p))),
   ("functions", fun _ => s!"{(a.functions p).filterMap fun f => (fnCheck (a.functions p) (a.nodeStates p f.name) f).map fun x => (f.name, failName x)}"),
   ("calls", fun _ => s!"{(callRejections c (a.derives p)).map (·.site)}"),
   ("states", fun _ => s!"{((stateRejections (a.stateParams p) (a.source p) c (a.derives p)).take 6).map fun x => (x.point.fn, x.point.pos, x.point.phase, faultName x.fault)}"),
   ("contexts", fun _ => s!"{(sourceRejections (a.params p) (a.source p) (a.typing p)).map fun x => (x.rule, x.location)}"),
   ("certificates", fun _ => s!"{(a.certified p).filterMap fun l => ((a.judges p).certificate l).map fun x => (x.rule, x.payload)}")]

def judge (p : SourceProgram) : IO Unit := do
  let g := inputs p none 64
  let (r, a) ← timed fun _ => readParallel g p
  match r with
  | .error es => say s!"VERDICT unread body: {short (toString (repr (es.map fun e => (e.form, e.site.map fun x => (x.start, x.stop)))))}, {a} ms"
  | .ok r =>
    let unread := r.unread.filter fun u => !([u.form] == [.unselectedEntry])
    let (n, b) ← timed fun _ => unread.length
    say s!" readParallel {a} + {b} ms, entry {r.unread.length == n}, unread {n}, sites {r.code.sites.length}"
    if n != 0 then
      say s!"VERDICT unread {n}: {short (toString (repr (unread.map fun u => (u.form, u.site.start, u.site.stop))))}"
      return
    let a := shared g p.stdRoot r
    let c := a.symbolic p
    let (st, t) ← timed fun _ => statesOf c (a.derives p)
    say s!" statesOf {st.length} in {t} ms"
    let parts := checkParts g p r a c st
    let whys := reasons g p r a c
    let mut failed : List String := []
    for (name, f) in parts do
      let (ok, ms) ← timed f
      if ms > 500 || !ok then say s!"  {name}: {ok} in {ms} ms"
      if !ok then
        failed := failed ++ [name]
        if let some w := whys.lookup name then say s!"   why {name}: {String.ofList ((w ()).toList.take 600)}"
    say s!"VERDICT {if failed.isEmpty then "accept" else "no accept"} {failed}"

end Probe

def main (args : List String) : IO UInt32 := do
  let mode :: path :: _ := args | return 2
  let p ← Probe.program path
  let t0 ← IO.monoMsNow
  if mode == "judge" then Probe.judge p
  else
    let g := inputs p none 64
    let b := builtOf g p
    let o := outerOf b
    let prm := rowInputs b o (selectedOf b)
    Probe.say s!"built, boundaries {prm.boundaries.isSome}, no signatures {(SiteTypes.read b.source).signatures.isEmpty}: {(← IO.monoMsNow) - t0} ms"
    if mode == "types" then
      Probe.types b.source prm
      return 0
    if mode == "join" || mode == "both" then
      for f in b.source.fns.filterMap fun f => b.source.fn? f.name do Probe.joins (mode == "both") b.source prm f
      return 0
    let tally ← IO.mkRef {}
    let seen ← IO.mkRef []
    let s ← Probe.siteList tally seen (mode == "lazy") prm b.source
    Probe.say s!"SITES {repr s}"
    Probe.say s!"TOTAL {(← IO.monoMsNow) - t0} ms {repr (← tally.get)}"
    if mode == "compare" then
      let (same, ms) ← Probe.timed fun _ => sitesOf prm b.source == s
      Probe.say s!"SAME as sitesOf: {same}, sitesOf took {ms} ms"
  Probe.say s!"ELAPSED {(← IO.monoMsNow) - t0} ms"
  return 0
