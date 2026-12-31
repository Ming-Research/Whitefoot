import Fixtures.ArrivalMoments
import Fixtures.EntryReturnInstances
import Whitefoot.ClauseReadStatements

/-!
# What the parts of `ClauseReadsAvailable` conclude, at real steps

One program is run from its start: a call of a function whose contract reads
through its reference parameter, before and after the write it makes, and
invariants of `main` that read through references, before a loop, at its header,
where the body binds the reference again, and between the ends of two blocks.
At each step that reaches one of them, the conclusion of the part of
`Whitefoot/ClauseReadStatements.lean` is computed over the arrival, the state
and the trace there:

- `EntryReads`: at the called function's first arrival;
- `ReturnReads`: at its return, with the store and the history of the machine in
  which the call ended;
- `InvariantRoots` and `InvariantReads`: at each invariant statement passed, at
  the loop's header as it is entered and as it is gone round to.

Each is computed again of arrivals that are wrong in one way: every reference
ended, every place emptied, or the names placed nowhere. None holds then. A
program whose invariant reads a reference to a binding of the block that ended
before it gives no `InvariantRoots` there; acceptance refuses it
(`ClauseReadCounterexamples.InBody.twoBlocks`).

As in `StatementInstances.lean`, a conclusion about every valuation that covers
the arrival is computed under the arrival's own, which covers it. The setting
folds no named constant.
-/

namespace ClauseReadInstances

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments

/-! ## The checks, each with what it proves -/

section Checks

variable {σ : StateSetting}

/-- `ReferentThere` of a reference to one place. -/
def referentB (σ : StateSetting) (s : Store) (ty : σ.Ty) : Held → Bool
  | .ref p ks => (captureContents s (.ref p ks)).any fun w => typedHeld σ (.owned w) ty
  | _ => false

def rootLiveB (st : State σ) (a : ArrivalAt σ) (x : String) (through : Bool) : Bool :=
  (a.place x).any fun p => (a.store.get? p).any fun h =>
    (((st.rootVer x).bind st.tyOf).all fun ty => (σ.referent ty).isSome || EntryReturnInstances.ownedB h) && (!through ||
    (σ.refValid a.history p.root && (st.rootVer x).any fun ver => (st.tyOf ver).any fun ty =>
      (σ.referent ty).any fun rty => referentB σ a.store rty h))

theorem rootLiveB_sound {st : State σ} {a : ArrivalAt σ} {x : String} {through : Bool}
    (h : rootLiveB st a x through = true) : RootLive σ st a x through := by
  simp only [rootLiveB, Option.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨p, hp, held, hh, plain, e⟩ := h
  refine ⟨p, held, hp, hh, fun ver ty hv ht none_ => ?_, fun yes => ?_⟩
  · simp only [hv, Option.bind_some, ht, Option.all_some, none_, Option.isSome_none, Bool.false_or] at plain
    exact EntryReturnInstances.ownedB_sound plain
  rcases e with no | ⟨valid, ver, hv, ty, ht, rty, hr, there⟩
  · rw [yes] at no
    cases no
  · cases held with
    | ref q ks =>
      simp only [referentB, Option.any_eq_true] at there
      obtain ⟨w, hw, typed⟩ := there
      exact ⟨valid, trivial, ver, ty, rty, hv, ht, hr, w, hw, typed⟩
    | owned _ => simp [referentB] at there
    | range _ _ _ => simp [referentB] at there

def usesLiveB (st : State σ) (a : ArrivalAt σ) (ss : List Stated) (counter : Option String) : Bool :=
  ss.all fun s => s.readUses.all fun u => (u.scope.any fun b => b.var == u.root) || (counter == some u.root ||
    match st.names.lookup u.root with
    | some x => rootLiveB st a x u.selection.isSome
    | none => true)

theorem usesLiveB_sound {st : State σ} {a : ArrivalAt σ} {ss : List Stated} {counter : Option String}
    (h : usesLiveB st a ss counter = true) : UsesLive σ st a ss counter := by
  intro s hs u hu free other x hx
  have e := List.all_eq_true.mp (List.all_eq_true.mp h s hs) u hu
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, hx] at e
  rcases e with ⟨b, hb, same⟩ | same | live
  · exact absurd same (free b hb)
  · exact absurd same other
  · exact rootLiveB_sound live

def endpointsLiveB (st : State σ) (a : ArrivalAt σ) (h : HeaderInfo) : Bool :=
  h.endpoints.all fun y => match st.names.lookup y with
    | some x => rootLiveB st a x false
    | none => true

theorem endpointsLiveB_sound {st : State σ} {a : ArrivalAt σ} {h : HeaderInfo}
    (e : endpointsLiveB st a h = true) : EndpointsLive σ st a h := by
  intro y hy x hx
  have e := List.all_eq_true.mp e y hy
  simp only [hx] at e
  exact rootLiveB_sound e

/-- `ReadUse.available` of a use under no binder, through a reference to one
place where it goes through one. -/
def availableB (f : RelFrame σ.toRelSetting) (u : ReadUse) : Bool :=
  u.scope.isEmpty && match u.selection with
    | none => readHolds σ.toRelSetting f (.name u.root) &&
        (f.lookup u.root).all fun e => (σ.referent e.ty).isSome || EntryReturnInstances.ownedB e.held
    | some atEntry => (f.lookup u.root).any fun e => σ.refValid f.history e.root &&
        (σ.referent e.ty).any fun ty => match e.held with
          | .ref p ks => (captureContents (if atEntry then f.entry else f.now) (.ref p ks)).any fun w =>
              typedHeld σ (.owned w) ty &&
                (observePath σ (fun _ => none)
                  (u.term.observation fun t =>
                    ((evalInt σ.toRelSetting f t).map ObservationStep.index).getD .missing)
                  [] ty (some w) false).all fun p => p.support || p.typed
          | _ => false

theorem availableB_sound {f : RelFrame σ.toRelSetting} {u : ReadUse} (h : availableB f u = true) :
    u.available σ f := by
  obtain ⟨scope, root, term, selection⟩ := u
  simp only [availableB, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨rfl, h⟩ := h
  cases selection with
  | none =>
    simp only [Bool.and_eq_true] at h
    refine ⟨h.1, fun e he plain => ?_⟩
    have owned := h.2
    simp only [he, Option.all_some, plain, Option.isSome_none, Bool.false_or] at owned
    exact EntryReturnInstances.ownedB_sound owned
  | some atEntry =>
    simp only [Option.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨name, held_root, held, ety⟩, he, valid, ty, hty, h⟩ := h
    cases held with
    | owned _ => cases h
    | range _ _ _ => cases h
    | ref p ks =>
      simp only [Option.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨w, hw, typed, parts⟩ := h
      exact ⟨_, ty, w, he, valid, hty, hw, typed, parts⟩

/-- `ReadSources`, for the setting that folds no constant. -/
def sourcesB (st : State σ) (v : SValuation) (a : ArrivalAt σ) (us : List ReadUse) : Bool :=
  let f := pointFrame σ st v a
  us.all fun u => availableB f u && match u.selection with
    | none => true
    | some atEntry => ((st.names.lookup u.root).bind st.rootVer).all fun ver => !st.readsTarget ver ||
        (f.lookup u.root).any fun e => (σ.referent e.ty).any fun ty =>
          match (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v (evalAll σ v st)) with
          | [t] => targetAt σ st v (if atEntry then a.entry else a.store) t e.held ty
          | _ => false

theorem sourcesB_sound (constants : ∀ x, σ.constant x = none) {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    {us : List ReadUse} (h : sourcesB st v a us = true) : ReadSources σ st v a us := by
  intro u hu
  have e := List.all_eq_true.mp h u hu
  simp only [Bool.and_eq_true] at e
  refine ⟨fun x _ _ hx => ?_, availableB_sound e.1, fun atEntry some_ r ver hr hver reads => ?_⟩
  · rw [constants x] at hx
    cases hx
  · have e := e.2
    simp only [some_, hr, Option.bind_some, hver, Option.all_some, reads, Bool.not_true, Bool.false_or,
      Option.any_eq_true] at e
    obtain ⟨entry, he, ty, hty, e⟩ := e
    split at e
    · rename_i t ht
      exact ⟨entry, ty, he, hty, t, ht, e⟩
    · cases e

end Checks

/-! ## The wrong arrivals -/

section Wrong

variable {d : TypeDecls}

/-- The trace after the end of every binding the store holds. -/
def allEnded (s : Store) (t : History) : History := t.push ⟨[], .scopeEnd (s.roots.map (·.1)), [], false⟩

/-- The arrival with every reference ended. -/
def ended (a : ArrivalAt (tracedOf d)) : ArrivalAt (tracedOf d) :=
  { a with history := allEnded a.store a.history }

/-- The arrival with nothing in its stores. -/
def emptied (a : ArrivalAt (tracedOf d)) : ArrivalAt (tracedOf d) :=
  { a with store := { a.store with roots := [] }, entry := { a.entry with roots := [] } }

end Wrong

/-! ## The steps -/

/-- What was computed at one place that reads clauses: whether a clause reads
through a reference, whether the arrival is one the statement speaks of, each
conclusion, what the conclusions come to at the wrong arrivals, and whether an
invariant reads through a reference whose version there is a join's. -/
structure Shown where
  text : String
  through : Bool
  covered : Bool
  holds : List Bool
  wrong : List Bool
  joined : Bool := false
  deriving Repr

def readThrough (ss : List Stated) : Bool := ss.any fun s => s.readUses.any (·.selection.isSome)

/-- Whether a use reads through a reference whose version in the state is a
join's, made of the versions its arms give it. -/
def readsJoined {σ : StateSetting} (st : State σ) (us : List ReadUse) : Bool :=
  us.any fun u => u.selection.isSome &&
    (((st.names.lookup u.root).bind st.rootVer).bind st.node?).any fun n => match n.kind with
      | NodeKind.ver (Ver.joined ..) => true
      | _ => false

/-- The signature of the entry from which a point is reached by steps. -/
def entrySigOf {σ : StateSetting} (c : SrcCode σ) : Nat → SPt → Option (EntrySig σ)
  | 0, _ => none
  | n + 1, q =>
    match SymCode.into c q with
    | .entry sig => some sig
    | .step r _ => entrySigOf c n r
    | _ => none

section OnWay

variable {d : TypeDecls} [DecidableEq (tracedOf d).Ty]

/-- The invariants read at a point on the way of a step from `p`, and what a
return there reads. `finish` gives the machine in which a call on the way
ended, with the activation it ran and its result, and `next` is the trace once
the caller goes on. -/
def shownAt (c : SrcCode (tracedOf d)) (derives : State (tracedOf d) → Obligation → Bool)
    (atEnd : Store × History) (finish : Option (ActId × Owned)) (next : History) (later : SValuation)
    (took : String → Option Nat) (p : SPt) (a0 : ArrivalAt (tracedOf d)) (v0 : SValuation) (text : String)
    (q : SPt) : Except String (List Shown) :=
  let σ := tracedOf d
  let to_ := walk id recorded c derives atEnd later took p a0 v0 8
  let along := fun (r : SPt) (acts : List (Act σ)) =>
    (if r == p then Except.ok (a0, v0) else (to_ r).map fun (a, v, _) => (a, v)).bind fun (a, v) =>
      match stateAt c derives r with
      | none => Except.error s!"{text}: no state"
      | some st => match takeActsWith recorded later st acts a v with
        | some (b, w) => Except.ok (b, placed w b, st.applyAll acts)
        | none => Except.error s!"{text}: the acts are not taken"
  let covers := fun (S : State σ) (b : ArrivalAt σ) (w : SValuation) =>
    (checkCovers σ S b w fun _ => "").problems.isEmpty
  match SymCode.into c q with
  | .invariant r acts inv _ => do
    let (b, w, S) ← along r acts
    let ss := [Stated.rel inv.rel]
    let roots := fun (b : ArrivalAt σ) => usesLiveB S b ss none
    let reads := fun (b : ArrivalAt σ) (w : SValuation) =>
      sourcesB S w b (ss.flatMap Stated.readUses) && frameReads σ (pointFrame σ S w b) (S.readsFor ss)
    return [{ text := s!"{text}, invariant {inv.name}", through := readThrough ss, covered := covers S b w
              holds := [ss.all fun s => (statedFailure σ.toRelSetting (S.placeCtx s) .localInvariant s).isNone,
                roots b, reads b w]
              wrong := [roots (ended b), roots (emptied b), reads (ended b) w, reads (emptied b) w,
                reads b { w with place := fun _ => none }]
              joined := readsJoined S (ss.flatMap Stated.readUses) }]
  | .header e eacts h => do
    let some est := stateAt c derives e | .error s!"{text}: no state where the loop is entered"
    let inputs : List ((SPt × List (Act σ)) × Bool) :=
      (SymCode.nextInputs c q).map (·, true) ++ [((e, eacts), false)]
    let some ((b, w, S), again) := inputs.findSome? fun ((r, acts), again) =>
        ((along r acts).toOption).map (·, again)
      | .error s!"{text}: no input of the header is taken"
    let (_, v, _) ← to_ q
    let ss := h.stated
    let uses := ss.flatMap Stated.readUses
    let batch := if again then nextBatchState S h else baseBatchState S h
    let ends := if again then batch else S
    let values := headerValues σ derives (est.applyAll eacts) h
    let roots := fun (b : ArrivalAt σ) => usesLiveB S b ss (h.counted.map (·.name)) && endpointsLiveB S b h &&
      (!again || h.counted.all fun x => rootLiveB S b x.next false)
    let atHeader := fun (b : ArrivalAt σ) (v : SValuation) => sourcesB values v b uses
    let atInput := fun (b : ArrivalAt σ) (w : SValuation) =>
      frameReads σ (pointFrame σ ends w b) (ends.valueReads h.endpoints) &&
        frameReads σ (pointFrame σ batch w b) (batch.readsFor ss) && sourcesB batch w b uses
    return [{ text := s!"{text}, the header {if again then "gone round to" else "entered"}"
              through := readThrough ss, covered := covers S b w && covers values b v
              holds := [ss.all fun s => (statedFailure σ.toRelSetting (values.placeCtx s) .headerInvariant s).isNone,
                roots b, atHeader b v, atInput b w]
              wrong := [roots (ended b), roots (emptied b), atHeader (ended b) v, atHeader (emptied b) v,
                atHeader b { v with place := fun _ => none }, atInput (ended b) w, atInput (emptied b) w,
                atInput b { w with place := fun _ => none }]
              joined := readsJoined batch uses }]
  | .continuation r before info _ => do
    let some (act, value) := finish | return []
    let (a1, w, S) ← along r before
    let params : List (RootEntry σ.toRelSetting) := info.ctx.params.filterMap fun (x, ty) =>
      (((info.values ++ info.refs).lookup x).bind fun y => contentIn (evalAll σ w S) (S.canon y)).map
        fun held => { name := x, root := .binding act (entryName x), held, ty }
    let result : RootEntry σ.toRelSetting :=
      { name := info.contract.result, root := .binding act info.contract.result, held := .owned value,
        ty := info.resultTy }
    let ss := info.returnClauses.map (·.1)
    let reads := fun (now : Store) (t : History) =>
      (ss.flatMap Stated.readUses).all (availableB (returnFrame σ params result a1.store now t))
    return [{ text := s!"{text}, return of {info.callee}", through := readThrough ss
              covered := covers S a1 w && EntryReturnInstances.argsB S info w params
              holds := [reads atEnd.1 atEnd.2]
              -- The last is the machine in which the caller goes on, where the
              -- callee's bindings have ended.
              wrong := [reads atEnd.1 (allEnded atEnd.1 atEnd.2), reads { atEnd.1 with roots := [] } atEnd.2,
                reads atEnd.1 next] }]
  | _ => .ok []

end OnWay

/-- What a run of `main` shows, step by step, as `ArrivalMoments.stepsOf` finds
the steps. -/
def shownOf (prm : RowParams) (text : String) : List (Except String (List Shown)) :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := tracedOf (typeDeclsOf tree)
    let src := readSource tree
    let code : SourceCode := { source := src, params := prm }
    let sym : SrcCode σ := Kernel.srcCode prm (tracedParams tree) src
    let derives : State σ → Obligation → Bool := ObligationProblem.derives
    let F : FactsSpec σ := { src, sym, derives, hist := fun t => t, referent := referentBinding }
    let ks : List FactsCarry := match machines code with
      | [] => []
      | m :: rest => (rest.foldl (init := [factsStart F m]) fun ks m =>
          match ks with
          | k :: _ =>
            let arrivals := stepArrivals k.prev m
            factsFrom F k.records (withReturns code sym k arrivals) k.problems arrivals m :: ks
          | [] => []).reverse
    let read := fun (k : FactsCarry) (f : Frame SourcePt) =>
      arrivalRead σ F.hist F.referent (some k.records) [] f k.prev
    let value := fun (k : FactsCarry) (f : Frame SourcePt) =>
      witnessValuation src (read k f) f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
    let rowAt := fun (k : FactsCarry) (f : Frame SourcePt) => (k.prev.strand? []).bind fun strand =>
      match execRow strand.reach (Code.rowAt code f.point f.act) k.prev.store [] with
      | .ok store events c => some (k.prev.afterRow [] store events, c)
      | _ => none
    ks.zipIdx.filterMap fun (k', j) => do
      let f' ← atPoint k'.prev
      let earlier := (ks.take j).reverse
      let head := s!"{f'.point.fn} {f'.point.pos} {f'.point.phase}"
      match earlier.findSome? fun k => (atPoint k.prev).bind fun f => if f.act == f'.act then some (k, f) else none with
      | none => do
        -- The activation's first arrival.
        let sig ← entrySigOf sym 8 (SPt.of f'.point)
        let a := read k' f'
        let reads := fun (a : ArrivalAt σ) => (entryUses σ sig).all (availableB (entryFrame σ sig a))
        if (entryUses σ sig).isEmpty then none else
        return .ok [{ text := s!"{head}, entry", through := readThrough (entryClauses σ sig)
                      covered := sig.formed &&
                        sig.contract.requires.all (decideStated σ.toRelSetting (entryFrame σ sig a))
                      holds := [reads a], wrong := [reads (ended a), reads (emptied a)] }]
      | some (k, f) => return (do
        let some (after, c) := rowAt k f | .error s!"{head}: the row does not complete"
        let some (atEnd, finish) := (match c with
            | .call _ _ _ _ => earlier.findSome? fun k => (atPoint k.prev).bind fun g =>
                (rowAt k g).bind fun (m, c) => match c with
                  | .ret [v] => some (m, some (g.act, v))
                  | _ => none
            | _ => some (after, none) : Option (Machine SourcePt × Option (ActId × Owned)))
          | .error s!"{head}: the callee's last row does not complete"
        let (_, _, seen) ← walk id recorded sym derives (atEnd.store, atEnd.trace) (value k' f') (read k' f').took
          (SPt.of f.point) (read k f) (value k f) 8 (SPt.of f'.point)
        let shown ← seen.reverse.mapM fun (q, _) =>
          shownAt sym derives (atEnd.store, atEnd.trace) finish k'.prev.trace (value k' f') (read k' f').took
            (SPt.of f.point) (read k f) (value k f) head q
        return shown.flatten : Except String (List Shown))

/-! ## The program -/

/-- `main` holds `r` over the call and reads through it before the loop, at the
loop's header, where the body binds it again, and `held` reads through `name`
between the ends of two blocks: the inner one binds `t`, which `p` refers to
once it has run, and the outer one `o`, which `q` refers to. -/
def readBetween (name : String) : String := program
  ("fn bump(slot: &u64) -> made: u64 writes(slot) contract {\n  requires slot^ <= 8_u64;\n" ++
    "  ensures entry(slot)^ <= slot^;\n} {\n  set slot^ = 9_u64;\n  return 4_u64;\n}\n\n")
  ["  let k = 1_u64;", "  let m = 2_u64;", "  let r = &k;", "  let p = &m;", "  let q = &m;",
    "  let x = bump(slot: &k);", "  invariant before: r^ <= 9_u64;", "  for (", "    i in 0_u64..2_u64,",
    "    invariant kept: r^ <= 9_u64", "  ) {", "    set r = &m;", "  }", "  if m == 2_u64 {", "    let o = 3_u64;",
    "    set q = &o;", "    if m == 2_u64 {", "      let t = 4_u64;", "      set p = &t;", "    }",
    s!"    invariant held: {name}^ <= 9_u64;", "  }", "  let e = m;"]

-- What takes `Unit` here is computed only by the checks below. Every file that
-- imports this one would compute a plain value again as it loads.
def shown (_ : Unit) := shownOf DeclaredPlaces.params (readBetween "q")

/-- The same with the invariant on the reference to the inner block's `t`. -/
def shownWrong (_ : Unit) := shownOf DeclaredPlaces.params (readBetween "p")

def all (steps : List (Except String (List Shown))) : List Shown :=
  steps.flatMap fun
    | .ok l => l
    | .error _ => []

def errors (steps : List (Except String (List Shown))) : List String :=
  steps.filterMap fun
    | .ok _ => none
    | .error e => some e

-- Each step can be checked, and each place that reads a clause is reached.
#guard errors (shown ()) == []
#guard (all (shown ())).map (·.text) == ["bump [0] 0, entry", "main [7] 0, return of bump", "main [7] 0, invariant before",
  "main [7] 2, the header entered", "main [7] 2, the header gone round to", "main [7] 2, the header gone round to",
  "main [9] 0, invariant held"]
-- Everywhere a clause reads through a reference, the hypotheses hold of the
-- arrival, and so does every conclusion.
#guard (all (shown ())).all fun s => s.through && s.covered && s.holds.all id
-- No conclusion holds of a wrong arrival.
#guard (all (shown ())).all fun s => s.wrong.all (!·)
-- With the invariant on the ended reference, its relation is formed as before
-- and the rest fails there, and only there.
#guard errors (shownWrong ()) == []
#guard (all (shownWrong ())).filterMap (fun s => if s.holds.all id then none else some (s.text, s.holds)) ==
  [("main [9] 0, invariant held", [true, false, false])]

/-! ## A joined reference, and one the loop leaves alone

`InvariantsReadThere` takes the one target of a joined reference from
`ReferencesSelect`, and the version of a reference a loop does not bind again
from the header's formation (`HeaderInfo.keptBy`). -/

/-- A loop's invariant reads a reference one arm of an `if` before it has bound
again, the arm run or not. The state does not know what `four` returns, so it
leaves neither arm out of the join. -/
def afterArm (taken : Bool) : String := program "fn four() -> made: u64 pure {\n  return 4_u64;\n}\n\n"
  ["  let k = 1_u64;", "  let m = 2_u64;", "  let r = &k;", "  let c = four();",
    s!"  if c == {if taken then 4 else 3}_u64 \{", "    set r = &m;", "  }", "  for (", "    i in 0_u64..2_u64,",
    "    invariant kept: r^ <= 9_u64", "  ) {", "    if i == 0_u64 {", "      let t = 1_u64;", "    }", "  }",
    "  let e = m;"]

/-- One arm of a loop's body binds `r` again, and neither loop binds `p`. -/
def aroundLoops : String := program ""
  ["  let k = 1_u64;", "  let m = 2_u64;", "  let p = &k;", "  let r = &k;", "  for (", "    i in 0_u64..2_u64,",
    "    invariant still: p^ <= 9_u64,", "    invariant kept: r^ <= 9_u64", "  ) {", "    if i == 0_u64 {",
    "      set r = &m;", "    }", "    for (", "      j in 0_u64..2_u64,", "      invariant inner: p^ <= 9_u64", "    ) {",
    "      let t = p^;", "    }", "    invariant body: r^ <= 9_u64;", "    set k = 3_u64;", "  }", "  let e = m;"]

def afterTaken (_ : Unit) := shownOf DeclaredPlaces.params (afterArm true)
def afterOther (_ : Unit) := shownOf DeclaredPlaces.params (afterArm false)
def shownAround (_ : Unit) := shownOf DeclaredPlaces.params aroundLoops

/-- The places of a run where a clause reads through a reference: the return of
`four` has no clause. -/
def readings (steps : List (Except String (List Shown))) : List Shown := (all steps).filter (·.through)

#guard errors (afterTaken ()) == [] && errors (afterOther ()) == [] && errors (shownAround ()) == []
-- The joined version is what is read at the loop after either arm, entered and
-- gone round to, and in the other program at the end of the body and on the way
-- round to the outer header.
#guard [afterTaken (), afterOther ()].all fun steps =>
  (readings steps).map (fun s => (s.text.endsWith "the header entered", s.joined)) ==
    [(true, true), (false, true), (false, true)]
#guard (all (shownAround ())).any fun s => s.joined && s.text.endsWith "invariant body"
#guard (all (shownAround ())).any fun s => s.joined && s.text.endsWith "the header gone round to"
-- `p`, which the inner loop reads, is no join's at its header.
#guard (all (shownAround ())).any fun s => !s.joined && s.text.endsWith "the header gone round to"
-- Every conclusion holds at each of these arrivals, and none at a wrong one.
#guard (readings (afterTaken ()) ++ readings (afterOther ()) ++ all (shownAround ())).all fun s => s.through && s.covered && s.holds.all id
#guard (readings (afterTaken ()) ++ readings (afterOther ()) ++ all (shownAround ())).all fun s => s.wrong.all (!·)

end ClauseReadInstances
