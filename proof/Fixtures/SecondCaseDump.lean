import Fixtures.SecondCasePath

namespace SecondCaseRuns.LoweredWalk.Dump
open Kernel OwnFixture StateProof PathInstances StatementInstances EntryReturnInstances ReferentVersions

abbrev T := secondCaseStateSetting

def path (p : SPath) : String := String.join (p.map fun | .index x => s!"[{x}]" | s => s!".{s.key}")
def act : Act T → String
  | .lit n .. => s!"lit {n}"
  | .read n r p => s!"read {n} := {r}{path p}"
  | .readThrough n .. => s!"readThrough {n}"
  | .row n .. => s!"row {n}"
  | .form n .. => s!"form {n}"
  | .declare x r .. => s!"declare {x} {r}"
  | .write r p .. => s!"write {r}{path p}"
  | .through r p .. => s!"through {r}{path p}"
  | .branch .. => "branch"
  | .binder .. => "binder"
  | .leave r => s!"leave {r}"
  | _ => "other"
def pt (p : SPt) : String := s!"{p.fn}{p.pos}/{p.phase}#{p.tag}"

def unsettled (t st : S) (a : A) (c : SValuation) (owned : String → Bool) (fixed : List String) : List String :=
  (t.nodes.filter fun n => !(st.has n.name || (NodeKind.computed n.kind || (NodeKind.named n.kind && owned n.name ||
    (fixed.contains n.name || (State.showsNode t a c n.name || State.showsEntry t a c n)))))).map (·.name)

def actsWhy (h : HistoryOf T) (later : SValuation) : S → List (Act T) → A → SValuation → String
  | _, [], _, _ => " acts-ok"
  | st, x :: xs, a, c =>
    let batch := supplied st x later
    match pinAct h later st x a c with
    | some (b, d) => actsWhy h later (st.perform x) xs b d
    | none =>
      s!" act {act x}: pins {pinsB st x batch} made {State.makesPinned st x} taken {(takeAct h later st (c.supply batch) a x).isSome} batch {batch.map fun p => (p.1, p.2.isSome)} new {newNodesB st (c.supply batch) x}"

def supportWhy (h : HistoryOf T) (later : SValuation) (body : Body String) (id : ActId) (st : S)
    (acts : List (Act T)) (a : A) (v : SValuation) : String :=
  s!" support {supportB h later body id st acts a v} rows {rowsApartHeld a.entry body id}" ++
    match splitWrite acts with
    | none => ""
    | some (pre, x, post) =>
      s!" pre {pre.all still} post {post.all fun x => !x.writes} write {act x}" ++
        match pinActs h later st pre a v with
        | none => " pre-fails"
        | some y => s!" cut {cutRowsB (st.applyAll pre) a body id} filled {filledB (st.applyAll pre) y.2 a x}"

def headerWhy (t enter : S) (h : HeaderInfo) (a : A) (v : SValuation) : String :=
  s!" headerPinned {headerPinned t enter h a v} unsettled {unsettled t enter a (HeaderInfo.pinnedAt h enter a v) (fun x => ((h.rootValues enter a).lookup x).isSome) []}"

def edgeWhy (later : SValuation) (body : Body String) (id : ActId) (m : M) (result : Option Owned) (z : Stand T)
    (q : SPt) : String :=
  let h := historyAt m
  let states := stateAt secondCaseSym secondCaseDerives
  s!"\n  edge {pt z.point} -> {pt q}" ++
  match SymCode.into secondCaseSym q with
  | .step p acts => match states p, states q with
    | some st, some t => s!" from {pt p}" ++ supportWhy h later body id st acts z.arrival z.value ++
        actsWhy h later st acts z.arrival z.value ++ match pinActs h later st acts z.arrival z.value with
          | some x => s!" unsettled {unsettled t (st.applyAll acts) x.1 x.2 (fun _ => false) []}"
          | none => ""
    | _, _ => " no state"
  | .header e eacts i =>
    let input := ((SymCode.nextInputs secondCaseSym q).find? fun x => decide (x.1 = z.point)).getD (e, eacts)
    match states input.1, states e, states q with
    | some st, some est, some t => s!" from {pt input.1}" ++ supportWhy h later body id st input.2 z.arrival z.value ++
        actsWhy h later st input.2 z.arrival z.value ++ match pinActs h later st input.2 z.arrival z.value with
          | some x =>
            let enter := est.applyAll eacts
            let inn := st.applyAll input.2
            s!" entered {enteredB body.row enter i x.1 x.2} binder {binderB i enter x.1 false} ends {endpointsB enter i x.1} cuts {headerCutsB body.row enter inn i x.1 x.2}" ++
            (match z.visit with
              | some (_, prev) => s!" repeated {repeatedB body.row enter inn i prev x.1 x.2} binder {binderB i enter x.1 true} unwritten {unwrittenB enter i prev x.1} next {nextB enter i prev x.1} ends {endpointsB (nextBatchState inn i) i x.1}"
              | none => " no visit") ++ headerWhy t enter i x.1 x.2
          | none => ""
    | _, _, _ => " no state"
  | .continuation p before info after =>
    match states p, states q, result with
    | some st, some t, some w =>
      supportWhy h later body id st before z.arrival z.value ++ actsWhy h later st before z.arrival z.value ++
      match pinActs h later st before z.arrival z.value with
      | none => ""
      | some x =>
        let mid := st.applyAll before
        match takenFrom m.store (writtenPlaces mid info x.2 x.1.store) x.1.store with
        | none => " store-not-taken"
        | some left =>
          let back : A := { x.1 with store := left }
          let result : RootEntry T.toRelSetting :=
            { name := info.contract.result, root := .binding ([], 0) info.contract.result, held := .owned w,
              ty := info.resultTy }
          let params := paramsOf mid info x.2
          let v := placed ((renewed mid x.2 later).supply
            (writtenInputs mid info back ++ [(info.result, some result.held)])) back
          let cont := callContinuation T mid info
          s!" known {mid.known.isEmpty} ens {info.contract.ensures.isEmpty} carried {info.carriedPosts.isEmpty} typed {T.typed w info.resultTy} returned {returnedB mid info x.2 x.1 back params result} params {params.length} args {argsB mid info x.2 params} inputs {inputsB mid info back v} keeps {keepsB mid x.2 v} result {sameHeld (contentIn (evalAll T v cont) info.result) (some result.held)} unsettled {unsettled cont mid back v (CallInfo.regionNew info mid) [info.result]} after {after.map act}" ++
          s!" compared {callCompared T mid info x.2 x.1.store params} shown {shownAlike T mid x.2 x.1 back (callPlaces T mid info x.2 x.1.store)} lookups {lookupsKept mid x.1 back (callPlaces T mid info x.2 x.1.store)} names {namesRead (returnFrame T params result x.1.store back.store back.history) (info.returnClauses.flatMap fun x => x.1.readUses)} stored {storeTyped T mid back} executed {rowExecuted T info.callee params result x.1.store back.store} agrees {rowAgrees T mid info x.2 x.1 back params} written {(writtenPlaces mid info x.2 x.1.store).length}" ++
          actsWhy h later cont after back v ++ match pinActs h later cont after back v with
            | some y => s!" last {unsettled t (cont.applyAll after) y.1 y.2 (fun _ => false) []}"
            | none => ""
    | _, _, r => s!" no state or result {r.isSome}"
  | .entry _ => " entry"
  | .join .. => " join"
  | .invariant .. => " invariant"

def edgesWhy (later : SValuation) (body : Body String) (id : ActId) (m : M) (result : Option Owned) :
    List SPt → Stand T → String
  | [], z =>
    s!" read {(readsTo secondCaseSym secondCaseDerives z m.store (ValidityDigest.ofTrace m.trace)).isSome}" ++
      match stateAt secondCaseSym secondCaseDerives z.point with
      | some st => s!" params {parametersB st} untouched {untouchedB T st z.value z.arrival { z.arrival with store := m.store }}"
      | none => ""
  | q :: qs, z => match edgeTo later body id m result z q with
    | some y => edgesWhy later body id m result qs y
    | none => edgeWhy later body id m result z q

def pointsWhy (m : M) (a : A) (body : Body String) (id : ActId) (result : Option Owned) :
    List SourcePt → Stand T × Wit → String
  | [], x => edgesWhy (witnessValuation secondCaseSource a id x.2.last x.2) body id m result [] x.1
  | q :: qs, x => match edgeWitness a id result x.2 q with
    | none => s!" no witness {q.pos}/{q.phase}"
    | some w =>
      let later := witnessValuation secondCaseSource a id q w
      let r := route x.1.point 8 (SPt.of q)
      match edgesTo later body id m result r x.1 with
      | some z => pointsWhy m a body id result qs (z, w)
      | none => s!" route {r.map pt}" ++ edgesWhy later body id m result r x.1

def why (prev m : M) (records : ArrivalState Pt) (old : List Trail) : String :=
  String.join ((readyOf m).map fun (id, f) => match reading.readAt records id f m, secondCasePointOf f.point with
    | some a, some p =>
      let p := sourcePoint p
      s!"\n {f.point} act {repr f.act} to {p.fn}{p.pos}/{p.phase}" ++
      match old.find? fun t => decide (t.act = f.act), secondCaseProg[f.point.1]? with
      | some t, _ => pointsWhy m a t.body t.act (resultAt prev id)
          (if t.wit.last == p then [] else sourcePath t.wit.last p) (t.stand, t.wit)
      | none, some body =>
        let later := witnessValuation secondCaseSource a f.act p { last := p }
        let history := ValidityDigest.ofTrace m.trace
        match entryTo later secondCaseSym secondCaseDerives f.act { fn := p.fn, pos := [] } m.store history with
        | some z => edgesWhy later body f.act m none (route z.point 8 (SPt.of p)) z
        | none =>
          let e : A := entryArrival f.act m.store history
          match SymCode.into secondCaseSym { fn := p.fn, pos := [] },
              stateAt secondCaseSym secondCaseDerives { fn := p.fn, pos := [] } with
          | .entry sig, some t => s!" entry {entryB sig e} outside {outsideB m.store f.act} params {sig.params.map (·.1)} unsettled {unsettled t {} e (placed later e) (fun _ => false) []} formed {sig.formed} apart {comparedApart T sig e.entry (entryFrame T sig e).roots} each {sig.params.map fun (x, ty, isRef) => paramB sig e x ty isRef} requires {sig.contract.requires.map (decideStated T.toRelSetting (entryFrame T sig e))} names {namesRead (entryFrame T sig e) (entryUses T sig)}"
          | _, _ => " no entry"
      | _, _ => " no body"
    | _, _ => " no arrival or point")

partial def run (m : M) (records : ArrivalState Pt) (ts : List Trail) (n : Nat) : String :=
  match nextMachines secondCaseLowered inputs m with
  | [] => s!"END at {n}, {m.strands.map fun s => s.frames.map (·.point)}, ended {m.ended.isSome}, trails {ts.map fun t => pt t.stand.point}"
  | x :: _ =>
    let records := arrivalsInto reading.joinOf reading.preds reading.opens records (stepArrivals m x) x
    match moveTrails m x records (readyOf x) ts with
    | some us => run x records us (n + 1)
    | none => s!"FAILED at {n + 1}{why m x records ts}"

#eval IO.println (
  let records := arrivalsInto reading.joinOf reading.preds reading.opens [] (startArrivals start) start
  match moveTrails start start records (readyOf start) [] with
  | some ts => run start records ts 0
  | none => s!"FAILED at start{why start start records []}")

end SecondCaseRuns.LoweredWalk.Dump
