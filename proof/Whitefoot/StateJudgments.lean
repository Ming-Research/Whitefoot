module

public import Whitefoot.StateAcceptance

/-!
# What each point's state refuses (chapters 8 and 11, part L8)

The judgments of acceptance that read part L8's states, beside a call's
(`callRejections`): the Domain of each operation row an act applies [OP-17],
the bound of each subscript [OP-4], the variant of each payload step [REF-1], the endpoints of each run of elements
[REF-4], what each end of an activation owes [REL-6], each invariant
statement, each type invariant [INV-2], the definedness of the reads of
each function's requirements [REL-4] and the formation of each invariant's
relation [REL-5]. Every one but the last asks the one derivation in
the state before the act, after the acts before it on the same edge; a
subscript's bound is asked where its offset has its value. Each
operand of an instance is a binding of its own there (`State.bindOperand`),
as a call's arguments are, so the relation asked is one over names in scope.

What a judgment cannot read it refuses: an act at a point with no state, a
row whose occurrence nothing reads, a subscript of a base with no length. So
an empty list says that each obligation was found and derived.

The definedness of the reads of a type invariant [REL-3] is not judged here,
since the symbolic code reads no declaration of a type.
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting}

/-- Why a site is refused: its point has no state, what it does is not read,
an operation's judgment rejects it, an obligation is not derived, or a
relation written there is not formed. -/
inductive SiteFault where
  | noState
  | unread (what : String)
  | operation (verdict : Verdict)
  | obligation (o : Obligation)
  | unformed (failure : Failure)
  | shadowing (name : String)
  | repeated (name : String)

/-- A refusal at a point of the symbolic code. -/
structure SiteRejection where
  point : SPt
  fault : SiteFault

/-- A point's refusals. -/
def refusedAt (p : SPt) (faults : List SiteFault) : List SiteRejection :=
  faults.map fun fault => { point := p, fault }

/-- Each list of acts a state goes through, with the point the acts are from
and the state before them, where there is one: every edge's, a loop's
next-header inputs' and a start's among them, a call's arguments before it and
the acts that take its result after it. -/
def SrcCode.transfers (c : SrcCode σ) (derives : State σ → Obligation → Bool) :
    List (SPt × Option (State σ) × List (Act σ)) :=
  let states := statesOf c derives
  let here := fun (p : SPt) => states.lookup p
  let from_ := fun (x : SPt × List (Act σ)) => (x.1, here x.1, x.2)
  (c.table.flatMap fun (_, into) =>
    match into with
    | .entry _ => []
    | .step p acts | .header p acts _ | .invariant p acts _ _ => [from_ (p, acts)]
    | .join _ _ inputs => inputs.map from_
    | .continuation p before info after =>
      [from_ (p, before), (p, (here p).map fun st => callContinuation σ (st.applyAll before) info, after)]) ++
    c.nexts.flatMap (fun x => x.2.map from_) ++ c.starts.map fun (p, before, _) => from_ (p, before)

/-- The acts of a list, each with the state before it. -/
def State.walkActs (st : State σ) : List (Act σ) → List (State σ × Act σ)
  | [] => []
  | a :: as => (st, a) :: (st.perform a).walkActs as

/-- The refusals of a judgment of single acts at every act of a symbolic
code. `owes` says which acts it judges at all, and so refuses where their
point has no state. -/
def actRejections (c : SrcCode σ) (derives : State σ → Obligation → Bool) (owes : Act σ → Bool)
    (judge : State σ → Act σ → List SiteFault) : List SiteRejection :=
  (c.transfers derives).flatMap fun (p, st, acts) =>
    match st with
    | some st => (st.walkActs acts).flatMap fun (here, a) =>
        if owes a then refusedAt p (judge here a) else []
    | none => refusedAt p ((acts.filter owes).map fun _ => .noState)

/-- A relation the one derivation is asked in a state, and refused where it
does not derive it. -/
def askRel (derives : State σ → Obligation → Bool) (st : State σ) (r : Rel) : List SiteFault :=
  let o : Obligation := .entails [] (.rel r)
  if derives st o then [] else [.obligation o]

/-! ## Operations -/

/-- The bindings of an occurrence's operands, in order. -/
def State.bindOperands (st : State σ) (args : List String) : State σ × List Term :=
  args.zipIdx.foldr (fun (x, i) (acc : State σ × List Term) =>
    let (view, t) := acc.1.bindOperand s!"operand {i}" s!"operand version {i}" x
    (view, t :: acc.2)) (st, [])

/-- The positive domain atom of an occurrence over its operands [REL-1], for
a row whose domain has a predicate: one of two operands and no written type
argument names their type by the first of them. -/
def domainAtom (row : ScalarRow) (occ : Occurrence) (operands : List Term) : Option Rel :=
  (row.pred occ.op).map fun p =>
    match occ.targs, operands with
    | [], [a, b] => .defined p.spelling a b
    | _, _ => .bare (.row p.spelling ((if occ.targs.isEmpty then occ.tys.take 1 else occ.targs).map tyName)
        (operands.foldr Terms.cons .nil))

-- spec OP-17 458b0a45f7a04a49
/-- OP-17 at an operation row's act: its occurrence's obligation, over the
operands' values, derived in the state before the act. -/
def judgeRowAct (sp : SourceStateParams σ) (derives : State σ → Obligation → Bool) (st : State σ) (r : String)
    (args : List String) : List SiteFault :=
  match sp.rowReading st r args with
  | none => [.unread s!"the row {r}"]
  | some .always => []
  | some (.occurrence inv bounds occ) =>
    match occ.op.select? inv bounds occ.targs occ.tys with
    | none => [.unread s!"the row {r}"]
    | some (row, _) =>
      let (view, operands) := st.bindOperands args
      let asked := fun (r : Rel) => derives view (.entails [] (.rel r))
      let named := operands.zipIdx.map fun (t, i) => (opdName i, t)
      match judgeOp17 inv bounds (fun r => if asked (r.substMany named) then .derived else .unproved)
          ((domainAtom row occ operands).any asked) occ with
      | .accept => []
      | v => [.operation v]

/-- The operation rows a symbolic code applies whose Domain is not derived. -/
def rowRejections (sp : SourceStateParams σ) (c : SrcCode σ) (derives : State σ → Obligation → Bool) :
    List SiteRejection :=
  actRejections c derives (fun | .row .. => true | _ => false) fun st a =>
    match a with
    | .row _ r args _ => judgeRowAct sp derives st r args
    | _ => []

/-! ## Subscripts and runs -/

/-- Where an act finds the storage its path is in: a root, or the value of a
reference. -/
inductive PathBase where
  | root (r : String)
  | through (ref : String)

/-- A place an act steps through or to. -/
structure ActPath where
  base : PathBase
  path : SPath

/-- The place an act reads, a measure's base among them, writes or refers to,
where it has one. -/
def Act.place? : Act σ → Option ActPath
  | .read _ r path | .form _ r path _ _ | .formRange _ _ r path _ _ _ | .write r path _ _
  | .measureAt _ r path _ => some ⟨.root r, path⟩
  | .readThrough _ ref path | .measureThrough _ ref path _ | .refPart _ ref path _ | .through ref path _ _ => some ⟨.through ref, path⟩
  | _ => none

/-- The binding of the value at a place, in a state that reads it there. -/
def State.bindPlace (st : State σ) (p : ActPath) : Option (State σ × Term × σ.Ty) :=
  let name := st.unused "the base read"
  let st := match p.base with
    | .root r => st.readPlace name r p.path
    | .through ref => st.readThrough name ref p.path
  (st.tyOf (st.canon name)).map fun ty =>
    let (view, t) := st.bindOperand "the base" "the base's version" name
    (view, t, ty)

/-- The binding of the value the measure `m` of a place is read of, in a state
that reads it there as a program's read of the measure does: where only the
measure is known of the place's version, the version's own value
(`State.readMeasured`). -/
def State.bindMeasured (st : State σ) (p : ActPath) (m : String) : Option (State σ × Term × σ.Ty) :=
  let name := st.unused "the base read"
  let st := match p.base with
    | .root r => st.readMeasured name r p.path m
    | .through ref => st.readMeasuredThrough name ref p.path m
  (st.tyOf (st.canon name)).map fun ty =>
    let (view, t) := st.bindOperand "the base" "the base's version" name
    (view, t, ty)

/-- The number of elements the offsets of a place select among, as a term of
the state with the bindings the term reads: the length of the run a reference
to one captured, a value of the reference alone [REF-4], and elsewhere the
`len` of the type's Measures cell, the literal the cell fixes or the measure
of the value there. It is none for a base whose cell gives none and for a
reference that may be to a run or to a whole value. -/
def State.lengthAt (st : State σ) (p : ActPath) : Option (State σ × Term) :=
  let captured := match p.base with
    | .root r => st.projectionOf r
    | .through ref => some ref
  let ofRun := fun (ref : String) =>
    let ts := st.targetsOf st.nodes.length ref
    if ts.isEmpty then none else some (ts.all (·.capture.isRun), ts.all (!·.capture.isRun))
  let whole := (st.bindMeasured p "len").bind fun (view, t, ty) =>
    match fixedLen σ ty t with
    | some n => some (view, n)
    | none => if σ.hasMeasure ty "len" then some (view, .measure t "len") else none
  match p.path, captured with
  | [], some ref =>
    match ofRun ref with
    | some (true, _) =>
      let (view, length) := st.lengthNode ref
      some (view.bindOperand "the length" "the length's version" length)
    | some (_, true) => whole
    | _ => none
  | _, _ => whole

/-- Whether an act gives a value or a version the name `n`. A write through a reference
gives none its own: it names each target's version by that target's number. -/
def Act.gives (n : String) : Act σ → Bool
  | .lit x .. | .read x .. | .readThrough x .. | .row x .. | .construct x .. | .measureThrough x ..
  | .measureAt x .. | .lengthOf x .. | .constant x .. | .own x .. | .form x .. | .refPart x .. => x == n
  | .formRange x len .. | .slice x len .. | .entries x len .. => x == n || len == n
  | .declare _ _ _ ver | .write _ _ _ ver | .atomic _ ver .. => ver == n
  | .through .. | .branch .. | .arm .. | .binder .. | .leave .. => false

/-- The acts up to the last that gives one of `names` its value. -/
def evaluating (names : List String) (acts : List (Act σ)) : List (Act σ) :=
  (acts.reverse.dropWhile fun a => !names.any a.gives).reverse

/-- The names a place is read by up to its first `n` steps: the reference it
goes through, then the offsets of the subscripts among them. -/
def ActPath.namesTo (p : ActPath) (n : Nat) : List String :=
  (match p.base with | .root _ => [] | .through ref => [ref]) ++
    SPath.subscripts (p.path.take n)

-- spec OP-4 1c0cac0e07344a56
-- spec OP-4 98885602a15b9de6
/-- OP-4 at each subscript of a place an act uses after the acts `done` of its
edge, `st` being the state before them: the offset is below the length of the
base it selects in, the place before it. Each is judged where the base and its
own offset have been evaluated, before the offsets of the subscripts after it:
a row that stops there has evaluated no more. A chain owes one for each
subscript, each judged on its own. An assignment's target owes the same. -/
def judgeSubscriptsWith (derives : State σ → Obligation → Bool) (advance : State σ → List (Act σ) → State σ)
    (st : State σ) (done : List (Act σ)) (p : ActPath) :
    List SiteFault :=
  p.path.zipIdx.flatMap fun (s, k) =>
    match s with
    | .index i =>
      match (advance st (evaluating (p.namesTo (k + 1)) done)).lengthAt { p with path := p.path.take k } with
      | some (view, len) =>
        let (view, offset) := view.bindOperand "the offset" "the offset's version" i
        askRel derives view (rLt offset len)
      | none => [.unread s!"the length a subscript by {i} selects in"]
    | _ => []

def judgeSubscripts (derives : State σ → Obligation → Bool) (st : State σ) (done : List (Act σ)) (p : ActPath) :
    List SiteFault :=
  judgeSubscriptsWith derives State.applyAll st done p

/-- The subscripts of a symbolic code's places whose bound is not derived,
those of the place a run is formed in among them. -/
def subscriptRejections (c : SrcCode σ) (derives : State σ → Obligation → Bool) : List SiteRejection :=
  (c.transfers derives).flatMap fun (p, st, acts) =>
    match st with
    | some st => acts.zipIdx.flatMap fun (a, n) =>
        refusedAt p (a.place?.toList.flatMap (judgeSubscripts derives st (acts.take n)))
    | none => refusedAt p
        ((acts.filter fun a => a.place?.any fun q => !q.path.subscripts.isEmpty).map fun _ => .noState)

/-- Whether a step names a variant's payload. -/
def SStep.ofPayload : SStep → Bool
  | .payload .. => true
  | _ => false

/-- Whether an act can give the state what a payload step of a place needs: an arm
gives the fact of its variant [STATE-2], and a scrutinee no place holds gets the root
the place is in. -/
def Act.opensPayload (base : PathBase) : Act σ → Bool
  | .arm .. => true
  | .declare _ root .. => match base with
    | .root r => root == r
    | .through _ => false
  | _ => false

/-- The acts up to the last that gives a place its first `n` steps, or gives a
payload step after them its enum or its variant. -/
def ActPath.settled (p : ActPath) (n : Nat) (acts : List (Act σ)) : List (Act σ) :=
  (acts.reverse.dropWhile fun a => !((p.namesTo n).any a.gives || a.opensPayload p.base)).reverse

-- spec REF-1 9f62f0068c7b9130
/-- REF-1 at each payload step of a place an act uses after the acts `done` of its
edge, `st` being the state before them: the state holds that the enum, the place
before the step, holds the variant. It is judged where that place has been evaluated.
A place through a reference an arm bound has no such step: the payload the reference
names was selected before, and the reference is judged by its validity [REF-2]. -/
def judgePayloads (derives : State σ → Obligation → Bool) (st : State σ) (done : List (Act σ)) (p : ActPath) :
    List SiteFault :=
  p.path.zipIdx.flatMap fun (s, k) =>
    match s with
    | .payload v _ =>
      match (st.applyAll (p.settled k done)).bindPlace { p with path := p.path.take k } with
      | some (view, enum, _) => askRel derives view (.isV enum false v)
      | none => [.unread s!"the enum a payload of {v} is selected in"]
    | _ => []

/-- The payload steps of a symbolic code's places whose variant is not derived. -/
def payloadRejections (c : SrcCode σ) (derives : State σ → Obligation → Bool) : List SiteRejection :=
  (c.transfers derives).flatMap fun (p, st, acts) =>
    match st with
    | some st => acts.zipIdx.flatMap fun (a, n) =>
        refusedAt p (a.place?.toList.flatMap (judgePayloads derives st (acts.take n)))
    | none => refusedAt p
        ((acts.filter fun a => a.place?.any fun q => q.path.any SStep.ofPayload).map fun _ => .noState)

/-- The acts of each edge that `transfers` lists, without the states. -/
def SrcCode.transferActs (c : SrcCode σ) : List (List (Act σ)) :=
  (c.table.flatMap fun (_, into) =>
    match into with
    | .entry _ => []
    | .step _ acts | .header _ acts _ | .invariant _ acts _ _ => [acts]
    | .join _ _ inputs => inputs.map (·.2)
    | .continuation _ before _ after => [before, after]) ++
    c.nexts.flatMap (fun x => x.2.map (·.2)) ++ c.starts.map fun (_, before, _) => before

theorem SrcCode.transfers_acts (c : SrcCode σ) (derives : State σ → Obligation → Bool) :
    ∀ x ∈ c.transfers derives, x.2.2 ∈ c.transferActs := by
  intro x hx
  unfold SrcCode.transfers at hx
  unfold SrcCode.transferActs
  rcases List.mem_append.mp hx with hx | hx
  · refine List.mem_append_left _ ?_
    rcases List.mem_append.mp hx with hx | hx
    · refine List.mem_append_left _ ?_
      obtain ⟨⟨p, into⟩, mem, hx⟩ := List.mem_flatMap.mp hx
      refine List.mem_flatMap.mpr ⟨(p, into), mem, ?_⟩
      cases into with
      | entry _ => cases hx
      | step q acts => cases List.mem_singleton.mp hx; exact List.mem_singleton.mpr rfl
      | header q acts h => cases List.mem_singleton.mp hx; exact List.mem_singleton.mpr rfl
      | invariant q acts inv site => cases List.mem_singleton.mp hx; exact List.mem_singleton.mpr rfl
      | join j fork inputs =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact List.mem_map.mpr ⟨y, hy, rfl⟩
      | continuation q before info after =>
        rcases List.mem_cons.mp hx with same | hx
        · cases same
          exact List.mem_cons_self
        · cases List.mem_singleton.mp hx
          exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
    · refine List.mem_append_right _ ?_
      obtain ⟨y, mem, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      exact List.mem_flatMap.mpr ⟨y, mem, List.mem_map.mpr ⟨z, hz, rfl⟩⟩
  · refine List.mem_append_right _ ?_
    obtain ⟨y, mem, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨y, mem, rfl⟩

/-- `payloadRejections` for compiled code: the states are formed only where some
place has a payload step. -/
def payloadRejectionsAsked (c : SrcCode σ) (derives : State σ → Obligation → Bool) : List SiteRejection :=
  if c.transferActs.any fun acts => acts.any fun a => a.place?.any fun q => q.path.any SStep.ofPayload then
    payloadRejections c derives
  else []

@[csimp] theorem payloadRejections_eq_asked : @payloadRejections = @payloadRejectionsAsked := by
  funext σ c derives
  unfold payloadRejectionsAsked
  split
  · rfl
  rename_i no
  unfold payloadRejections
  refine List.flatMap_eq_nil_iff.mpr fun ⟨p, st, acts⟩ hx => ?_
  have free : ∀ a ∈ acts, (a.place?.any fun q => q.path.any SStep.ofPayload) = false := by
    intro a ha
    cases h : a.place?.any fun q => q.path.any SStep.ofPayload with
    | false => rfl
    | true =>
      exact absurd (List.any_eq_true.mpr ⟨acts, c.transfers_acts derives _ hx, List.any_eq_true.mpr ⟨a, ha, h⟩⟩) no
  cases st with
  | none =>
    have empty : (acts.filter fun a => a.place?.any fun q => q.path.any SStep.ofPayload) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha => by rw [free a ha]; exact Bool.false_ne_true
    dsimp only
    rw [empty]
    rfl
  | some st =>
    refine List.flatMap_eq_nil_iff.mpr fun ⟨a, n⟩ ha => ?_
    have here := free a (List.fst_mem_of_mem_zipIdx ha)
    dsimp only
    cases place : a.place? with
    | none => rfl
    | some q =>
      rw [place] at here
      have here : q.path.any SStep.ofPayload = false := here
      have none : judgePayloads derives st (acts.take n) q = [] := by
        unfold judgePayloads
        refine List.flatMap_eq_nil_iff.mpr fun ⟨s, k⟩ hs => ?_
        have hs := List.fst_mem_of_mem_zipIdx hs
        cases s with
        | payload v f =>
          rw [List.any_eq_true.mpr ⟨_, hs, rfl⟩] at here
          cases here
        | _ => rfl
      rw [Option.toList_some, List.flatMap_cons, List.flatMap_nil, none]
      rfl

/-- REF-4 at the formation of a run of elements: the lower endpoint is at
most the upper one, asked before the base is read, as a row tests it, and the
upper at most the length of the base, a run taken through a reference having
the length of what that one names; a page's index is below the initialized page
count and a segment's below the length. A formation of no run is not read. -/
def judgeRange (derives : State σ → Obligation → Bool) (st : State σ) (root : String) (path : SPath) :
    Capture → List SiteFault
  | .interval _ lo hi parent =>
    let (ends, lower) := st.bindOperand "the lower endpoint" "the lower endpoint's version" lo
    let (ends, upper) := ends.bindOperand "the upper endpoint" "the upper endpoint's version" hi
    askRel derives ends (rLe lower upper) ++
      match st.lengthAt (match parent with | some ref => ⟨.through ref, []⟩ | none => ⟨.root root, path⟩) with
      | some (view, len) =>
        let (view, upper) := view.bindOperand "the upper endpoint" "the upper endpoint's version" hi
        askRel derives view (rLe upper len)
      | none => [.unread "the length a run is formed in"]
  | .page i =>
    match st.bindMeasured ⟨.root root, path⟩ MeasureCell.pageCount.name with
    | some (view, base, ty) =>
      if σ.hasMeasure ty MeasureCell.pageCount.name then
        let (view, index) := view.bindOperand "the page" "the page's version" i
        askRel derives view (rLt index (.measure base MeasureCell.pageCount.name))
      else [.unread "the page count a page is selected in"]
    | none => [.unread "the page count a page is selected in"]
  | .segment i =>
    match st.lengthAt ⟨.root root, path⟩ with
    | some (view, len) =>
      let (view, index) := view.bindOperand "the segment" "the segment's version" i
      askRel derives view (rLt index len)
    | none => [.unread "the length a segment is selected in"]
  | .all => []
  | .plain | .formal _ | .saved _ | .element .. | .entries .. => [.unread "the endpoints of a run"]

/-- The runs a symbolic code forms whose endpoints are not derived to lie in
their base. -/
def rangeRejections (c : SrcCode σ) (derives : State σ → Obligation → Bool) : List SiteRejection :=
  actRejections c derives (fun | .formRange .. | .slice .. => true | _ => false) fun st a =>
    match a with
    | .formRange _ _ root path _ selector _ => judgeRange derives st root path selector
    | .slice _ _ ref mode lo hi _ _ => judgeRange derives st "" [] (.interval mode lo hi (some ref))
    | _ => []

/-! ## Relations at points -/

/-- The first obligation of a list that is not derived in the state it is
asked in. -/
def firstRefused (derives : State σ → Obligation → Bool) (asked : Obligation → State σ) (os : List Obligation) :
    List SiteFault :=
  ((os.find? fun o => !derives (asked o) o).map SiteFault.obligation).toList

/-- As for firstRefused, report the original obligation at the first
failure. Classify prefixes before the search loses their successors. -/
def firstExitRefused (sig : EntrySig σ) (derives : State σ → Obligation → Bool)
    (asked : Obligation → State σ) (os : List Obligation) : List SiteFault :=
  ((ExitOccurrence.ofList os).find? fun o => !o.derived sig derives asked).toList.map
    fun o => .obligation o.obligation

-- spec REL-6 ec2356111529ce18
/-- What the ends of the activations owe that is not derived there [REL-6]:
each written postcondition the end selects, then each type invariant REL-3
gives as a postcondition, read of the value returned in the state at the end
(`exitState`). A route whose variant the result's type does not number is
not read. -/
def exitRejections (sp : SourceStateParams σ) (src : Source) (c : SrcCode σ)
    (derives : State σ → Obligation → Bool) : List SiteRejection :=
  c.exits.flatMap fun x =>
    let faults : List SiteFault :=
      match stateAt c derives x.point, (src.fn? x.point.fn).bind sp.entry, sp.declared x.point.fn with
      | none, _, _ => [.noState]
      | some st, some sig, some d =>
        let number := fun (rt : Route) => (σ.variants d.resultTy).bind (indexIn rt.variant)
        if sig.contract.ensures.any fun e => e.route.any fun rt => (number rt).isNone then
          [.unread "the variant a postcondition is routed by"]
        else if !st.readsVal x.value then [.unread "the value returned"]
        else
          let returned : CallInfo σ :=
            { callee := x.point.fn, contract := sig.contract, values := [], result := x.value,
              resultTy := d.resultTy, ctx := d.ctx, site := "" }
          firstExitRefused sig derives (exitState sig st (st.canon x.value))
            (owedAtExit sig.contract x.info false number ++ invariantsOwedAtExit returned)
      | _, _, _ => [.unread "the contract of the function that ends"]
    refusedAt x.point faults

/-- The invariant statements whose relation is not derived where they stand
[REL-6]. `State.localInvariant` adds the relation as a fact only where it is
derived, and this refuses the statement where it is not. -/
def invariantRejections (c : SrcCode σ) (derives : State σ → Obligation → Bool) : List SiteRejection :=
  c.table.flatMap fun (q, into) =>
    match into with
    | .invariant p acts inv _ =>
      let faults : List SiteFault := match stateAt c derives p with
        | none => [.noState]
        | some st =>
          let here := st.applyAll acts
          firstRefused derives (fun _ => here) (owedAtInvariant inv)
      refusedAt q faults
    | _ => []

-- spec REL-4 4c64d03e05a3b335
/-- The reads of the functions' requirements whose definedness is not derived
in the entry state after the requirements before theirs [REL-3, REL-4]. -/
def entryRejections (c : SrcCode σ) (derives : State σ → Obligation → Bool) : List SiteRejection :=
  c.table.flatMap fun (q, into) =>
    match into with
    | .entry sig =>
      let after := fun (earlier : List Stated) =>
        stateAtEntry σ { sig with ctx := {}, contract := { sig.contract with requires := earlier, ensures := [] } }
      refusedAt q (((owedAtEntry sig.contract).find? fun (earlier, o) => !derives (after earlier) o).map
        fun (_, o) => SiteFault.obligation o).toList
    | _ => []

/-! ## Type invariants -/

/-- The first type invariant a value of type `ty` carries whose relation is not
formed over its binder and the named constants it reads [REL-5]. -/
def carriedUnformed (σ : StateSetting) (ty : σ.Ty) : List SiteFault :=
  ((σ.carries ty).findSome? fun k =>
    let (binder, clause) := σ.carriedClause k
    statedFailure σ.toRelSetting { consts := clause.names, binder := some (binder, ty) } .typeInvariant clause).toList.map
      SiteFault.unformed

/-- The first type invariant a value of type `ty` carries that is not formed,
and the first that is not derived of the value `v` in a state [INV-2, REL-3]. -/
def judgeCarried (derives : State σ → Obligation → Bool) (st : State σ) (ty : σ.Ty) (v : String) : List SiteFault :=
  carriedUnformed σ ty ++
  let (view, t) := st.bindOperand "the value" "the value's version" v
  firstRefused derives (fun _ => view) <| (σ.carries ty).zipIdx.map fun (k, i) =>
    let (binder, clause) := σ.carriedClause k
    .holds .typeInvariant i (clause.substMany [(binder, t)]) none

/-- The roots of the states a symbolic code's atomic statements hold, each with
its function. -/
def SrcCode.atomicRoots (c : SrcCode σ) (derives : State σ → Obligation → Bool) : List (String × String) :=
  (c.transfers derives).flatMap fun (p, _, acts) => acts.filterMap fun
    | .atomic root .. => some (p.fn, root)
    | _ => none

/-- The type invariants of an object's state that a state does not derive of the
root the atomic statement holds it at, read there under the root's type. -/
def judgeLeft (derives : State σ → Obligation → Bool) (st : State σ) (root : String) : List SiteFault :=
  match (st.rootVer root).bind st.tyOf with
  | none => [.unread "an object's state"]
  | some ty =>
    if (σ.carries ty).isEmpty then []
    else
      let name := st.unused "the object's state"
      let seen := st.readPlace name root []
      if seen.readsVal name then judgeCarried derives seen ty name else [.unread "an object's state"]

-- spec REL-3 4a404f549b5621e9
/-- The type invariants not derived where REL-3 owes them besides at a call
and at an end: of each value a construction forms, of the value each object
is made with, which the prelude's function takes as a parameter [SHARE-1],
and of an object's state at each edge that leaves the block of the atomic
statement that holds it [SHARE-2]. -/
def typeInvariantRejections (c : SrcCode σ) (derives : State σ → Obligation → Bool) : List SiteRejection :=
  let atomics := c.atomicRoots derives
  let formed := actRejections c derives
    (fun
      | .construct _ _ _ ty | .lit _ _ ty => !(σ.carries ty).isEmpty
      | _ => false)
    fun st a => match a with
      | .construct name _ _ ty | .lit name _ ty => judgeCarried derives (st.perform a) ty name
      | _ => []
  let objects := c.objects.flatMap fun (p, acts, v) =>
    let faults : List SiteFault := match stateAt c derives p with
      | none => [.noState]
      | some st =>
        let here := st.applyAll acts
        match here.tyOf (here.canon v) with
        | some ty => judgeCarried derives here ty v
        | none => [.unread "the value an object is made with"]
    refusedAt p faults
  let left := (c.transfers derives).flatMap fun (p, st, acts) =>
    let held := fun (a : Act σ) => match a with
      | .leave root => if atomics.contains (p.fn, root) then some root else none
      | _ => none
    let faults : List SiteFault := match st with
      | none => (acts.filterMap held).map fun _ => .noState
      | some st => (st.walkActs acts).flatMap fun (here, a) => (held a).toList.flatMap (judgeLeft derives here)
    refusedAt p faults
  formed ++ objects ++ left

/-! ## The invariants' relations -/

-- spec REL-3 8d6169e0b9eb2ddb
/-- What a state gives a place in a body for a relation written there: each
name in scope with its root's type, and the named constants the relation
reads. -/
def State.placeCtx (st : State σ) (s : Stated) : PlaceCtx σ.toRelSetting :=
  { live := (st.names.map (·.1)).eraseDups.filterMap fun x =>
      (((st.names.lookup x).bind st.rootVer).bind st.tyOf).map (x, ·)
    consts := s.names.filter fun x => (σ.constant x).isSome }

/-- The relations a symbolic code's invariants write, with their place, the
point they are written at and the state they are read in, `states` giving the
state at a point: a loop's in the state its header gives the names in scope,
its counter's among them, and an invariant statement's in the state it stands
in. -/
def SrcCode.invariantSites (c : SrcCode σ) (derives : State σ → Obligation → Bool)
    (states : SPt → Option (State σ)) : List (SPt × PlaceKind × Option (State σ) × List Stated) :=
  c.table.filterMap fun (q, into) =>
    match into with
    | .header e acts h =>
      if h.stated.isEmpty then none
      else some (q, .headerInvariant, (states e).map fun st => headerValues σ derives (st.applyAll acts) h, h.stated)
    | .invariant p acts inv _ => some (q, .localInvariant, (states p).map (·.applyAll acts), [.rel inv.rel])
    | _ => none

/-- The names the source gives the bindings in scope at the statement of a
point [TYPE-6]. A binding a started call will deliver is among them before the
state has a value for it, since its join decides only when the value is there
[WAIT-3]. -/
def Source.namesAt (src : Source) (q : SPt) : List String :=
  ((src.fn? q.fn).map fun f => (scopeAt f q.pos).map (·.1)).getD []

/-- The bound variables of a relation that have the name of a binding in scope
or of a named constant, which TYPE-6 refuses as shadowing: a name the state has,
a loop's counter among them, or one of `scope`, the source's names there. So a
name the relation reads outside a variable's scope is none of its variables. -/
def State.shadowed (st : State σ) (s : Stated) (scope : List String) : List String :=
  match s with
  | .rel _ => []
  | .range c => (c.binders.map (·.var)).filter fun x =>
      (((st.names.lookup x).bind st.rootVer).bind st.tyOf).isSome || (σ.constant x).isSome || scope.contains x

/-- The names of a list that a later one repeats. -/
def repeatedNames : List String → List String
  | [] => []
  | x :: xs => if xs.contains x then x :: repeatedNames xs else repeatedNames xs

/-- The bound variables of a relation that a later one of its clause repeats.
Each is in scope at those after it [REL-3], so TYPE-6 refuses the later one. -/
def Stated.repeated : Stated → List String
  | .rel _ => []
  | .range c => repeatedNames (c.binders.map (·.var))

-- spec REL-5 9da26687ac4480b3
-- spec MSR-3 40c25f7548a22d8f
/-- The relations of a list of sites that are not formed at their place
[REL-5], and the bound variables that shadow a name there or repeat one of their
clause [TYPE-6]. `scope` gives the source's names at a point. The former
`entry(..)` is a postcondition's alone [MSR-3], so no invariant reads a
parameter at the function's entry through it. -/
def unformedAt (sites : List (SPt × PlaceKind × Option (State σ) × List Stated))
    (scope : SPt → List String := fun _ => []) : List SiteRejection :=
  sites.flatMap fun (q, k, st, ss) =>
    refusedAt q (match st with
      | none => [.noState]
      | some st => ss.flatMap fun s =>
        ((statedFailure σ.toRelSetting (st.placeCtx s) k s).map SiteFault.unformed).toList ++
          ((st.shadowed s (scope q)).map SiteFault.shadowing ++ s.repeated.map SiteFault.repeated))

/-- The invariants of a symbolic code whose relation is not formed where it is
written, a loop header's and an invariant statement's. No other judgment
reads their formation. -/
def formationRejections (src : Source) (c : SrcCode σ) (derives : State σ → Obligation → Bool) :
    List SiteRejection :=
  unformedAt (c.invariantSites derives (stateAt c derives)) src.namesAt

/-! ## Together -/

-- spec ERR-4 2dfbfc6bfeaeb4d0
/-- Everything the states of a symbolic code refuse but its calls' obligations
and those of its loop headers' batches (`callRejections`, `HeadersAccepted`).
That a header's invariants are formed is judged here, by
`formationRejections`. -/
def stateRejections (sp : SourceStateParams σ) (src : Source) (c : SrcCode σ)
    (derives : State σ → Obligation → Bool) : List SiteRejection :=
  rowRejections sp c derives ++ subscriptRejections c derives ++ payloadRejections c derives ++
    rangeRejections c derives ++
    exitRejections sp src c derives ++ invariantRejections c derives ++ typeInvariantRejections c derives ++
    entryRejections c derives ++ formationRejections src c derives

end Kernel
