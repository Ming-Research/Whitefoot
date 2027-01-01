module

public import Whitefoot.DescribeProof.Forms.ArgumentPrefix
public import Whitefoot.DescribeProof.Forms.ExchangedRows
public import Whitefoot.SourceRowsRealize
public import Whitefoot.OwnProofs.HostPlaces
public import Whitefoot.DescribeProof.HostComparison
public import Whitefoot.DescribeProof.HostPassed
public import Whitefoot.ViewsProof.ReadApart

/-! # The two cuts of a host reference argument

Keep the source occurrence even when its evaluation makes no access.
Independently locate the formation checked by chapter 7 at the full
parameter index. Identification of the two selections requires the reading.
-/

@[expose] public section

namespace Kernel.DescribeProof.HostCalls

open FormsProof CallAccess

variable {P : Type} {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
  {names : List (String × String)} {fuel : Nat} {args : List Tree} {cont : List Held → Row P}
  {initial : Store} {acc : List RowEvent}

/-- The inputs to a range before dropping or taking slots. The lower and
upper endpoints are relative to this occurrence's base, even for a slice
of a slice. The continuation receives them before any descriptor reads. -/
def rangeInputs (prm : RowParams) (src : Source) (act : ActId) (names : List (String × String))
    (fuel : Nat) (run : RunBorrow) (k : Held × Held × Held → Row P) : Row P :=
  withPlace prm src act names fuel (run.holder.getD run.base) fun q =>
    withRunBase run.holder.isSome q fun base =>
      withAtom prm src act names fuel run.lo fun lo =>
        withAtom prm src act names fuel run.hi fun hi => k (base, lo, hi)

private theorem inputsEnd (run : RunBorrow) :
    Ends (P := P) r (rangeInputs prm src act names fuel run) := by
  unfold rangeInputs
  refine Ends.andThen (ends_place prm src act names fuel (run.holder.getD run.base)) ?_
  intro q
  have base : Ends (P := P) r (withRunBase run.holder.isSome q) :=
    ends_of_upTo heldMark_names fun k =>
      UpTo.operands.runBase _ _ k (fun h => .finish (heldMark h)) fun h => UpTo.here h
  refine Ends.andThen base ?_
  intro b
  refine Ends.andThen (ends_atom prm src act names fuel run.lo) ?_
  intro lo
  refine Ends.andThen (ends_atom prm src act names fuel run.hi) ?_
  exact fun hi => Ends.gives (b, lo, hi)

/-- Split a successful source argument at the precise cut before withRun.
This uses the occurrence's walk, independently of the event comparison.
The input walk also determines the triple uniquely by Walks.unique. -/
theorem rangeCut {run : RunBorrow} {last : Store} {events : List RowEvent} {u : Held}
    (walk : Walks (Q := P) r initial (withRunOf prm src act names (fuel + 1) run)
      (.gives last events u)) :
    ∃ b lo hi t prior more, events = prior ++ more ∧
      Walks (Q := P) r initial (rangeInputs prm src act names fuel run) (.gives t prior (b, lo, hi)) ∧
      FormsProof.Passes (P := P) r initial (rangeInputs prm src act names fuel run) (.gives t prior (b, lo, hi)) ∧
      Walks (Q := P) r t (withRun (prm.subscript src run.step) b lo hi) (.gives last more u) := by
  let finish := fun v : Held × Held × Held =>
    withRun (Q := P) (prm.subscript src run.step) v.1 v.2.1 v.2.2
  have rest : ∀ v, Ends r (finish v) := fun v =>
    ends_of_upTo heldMark_names fun k =>
      UpTo.operands.run _ _ _ _ k (fun h => .finish (heldMark h)) fun h => UpTo.here h
  have both : Walks r initial (fun k => rangeInputs prm src act names fuel run fun v => finish v k)
      (.gives last events u) := by
    intro k acc
    have ran := walk k acc
    rw [withRunOf] at ran
    exact ran
  obtain ⟨e, first, pass⟩ := inputsEnd (P := P) (r := r) (prm := prm) (src := src)
    (act := act) (names := names) (fuel := fuel) run initial
  cases e with
  | stops why => cases Walks.unique both (Walks.bind_stops (V := finish) first)
  | gives t prior v =>
    obtain ⟨b, lo, hi⟩ := v
    obtain ⟨e, second, _⟩ := rest (b, lo, hi) t
    have same := Walks.unique both (Walks.bind (V := finish) first second)
    cases e with
    | stops why => cases same
    | gives after more value =>
      obtain ⟨rfl, eq, rfl⟩ := WalkEnd.gives.inj same
      exact ⟨b, lo, hi, t, prior, more, eq, first, pass, second⟩

/-- Apply the two pieces of evaluatedCut at a range occurrence. Even
when the next argument starts at the same access index, the base and
both endpoint values are fixed by this argument's own input walk. -/
theorem rangeAtArgument {start : Row P} {entry last : Store} {events : List RowEvent}
    {a token p : Tree} {run : RunBorrow} {u : Held}
    (kids : a.kids = [.node "borrow_expr" [token, p]]) (slice : runBorrow? p = some run)
    (path : RowPrefix r start entry (withAtoms prm src act names (fuel + 2) (a :: args) cont) initial acc)
    (walk : Walks (Q := P) r initial (withAtom prm src act names (fuel + 2) a) (.gives last events u)) :
    ∃ b lo hi t prior more, events = prior ++ more ∧
      Walks (Q := P) r initial (rangeInputs prm src act names fuel run) (.gives t prior (b, lo, hi)) ∧
      Walks (Q := P) r t (withRun (prm.subscript src run.step) b lo hi) (.gives last more u) ∧
      (∀ point : P, start.storeBefore r point entry (RowEvent.accesses (acc ++ prior)).length = some t) ∧
      ∀ t' es v, Walks (Q := P) r initial (rangeInputs prm src act names fuel run) (.gives t' es v) →
        v = (b, lo, hi) := by
  have actual : Walks (Q := P) r initial (withRunOf prm src act names (fuel + 1) run)
      (.gives last events u) := by
    intro k es
    simpa only [withAtom, kids, slice] using walk k es
  obtain ⟨b, lo, hi, t, prior, more, eq, inputs, pass, rest⟩ := rangeCut actual
  let next := fun h => withAtoms prm src act names (fuel + 2) args (ArgumentTail cont h)
  let finish := fun v : Held × Held × Held => withRun (prm.subscript src run.step) v.1 v.2.1 v.2.2 next
  have before : RowPrefix r start entry (rangeInputs prm src act names fuel run finish) initial acc := by
    rw [withAtoms] at path
    simp only [withAtom, kids, slice] at path
    rw [withRunOf] at path
    exact path
  have cut := prefix_after before (pass finish)
  refine ⟨b, lo, hi, t, prior, more, eq, inputs, rest, fun point => cut.storeBefore (point := point), ?_⟩
  intro t' es v other
  exact (WalkEnd.gives.inj (Walks.unique other inputs)).2.2

#print axioms rangeCut
#print axioms rangeAtArgument

private theorem operandCut {rest : List Tree} {fin : List Held → Row P} {s : Store}
    {es : List RowEvent} {values : List Held} {last : Store} {records : List RowEvent}
    (cut : ArgumentCut r prm src act names fuel args cont initial acc rest fin s es)
    (walk : Walks (Q := P) r s (withAtoms prm src act names fuel rest) (.gives last records values))
    {j : Nat} {u : Held} (hit : values[j]? = some u) :
    ∃ a tail k t prior after more, rest.drop j = a :: tail ∧
      ArgumentCut r prm src act names fuel args cont initial acc (a :: tail) k t prior ∧
      Walks (Q := P) r t (withAtom prm src act names fuel a) (.gives after more u) := by
  induction rest generalizing fin s es values last records j with
  | nil =>
    have empty : Walks (Q := P) r s (withAtoms prm src act names fuel [])
        (.gives s [] []) := fun _ _ => by rw [List.append_nil]; rfl
    obtain ⟨_, _, rfl⟩ := WalkEnd.gives.inj (Walks.unique walk empty)
    simp at hit
  | cons a tail ih =>
    obtain ⟨one, first, _⟩ := ends_atom (P := P) (r := r) prm src act names fuel a s
    cases one with
    | stops why =>
      have stop : Walks (Q := P) r s (withAtoms prm src act names fuel (a :: tail))
          (.stops why) := fun k evs =>
        first (fun x => withAtoms prm src act names fuel tail (ArgumentTail k x)) evs
      cases Walks.unique walk stop
    | gives t more h =>
      obtain ⟨end_, later, _⟩ := ends_atoms (P := P) (r := r) prm src act names fuel tail t
      cases end_ with
      | stops why =>
        have stop : Walks (Q := P) r s (withAtoms prm src act names fuel (a :: tail))
            (.stops why) := fun k evs =>
          (first (fun x => withAtoms prm src act names fuel tail (ArgumentTail k x)) evs).trans
            (later (ArgumentTail k h) _)
        cases Walks.unique walk stop
      | gives final events hs =>
        have both : Walks (Q := P) r s (withAtoms prm src act names fuel (a :: tail))
            (.gives final (more ++ events) (h :: hs)) := by
          intro k evs
          exact (first (fun x => withAtoms prm src act names fuel tail (ArgumentTail k x)) evs).trans
            ((later (ArgumentTail k h) (evs ++ more)).trans
              (congrArg (execRow r (k (h :: hs)) final) (List.append_assoc evs more events)))
        obtain ⟨_, _, rfl⟩ := WalkEnd.gives.inj (Walks.unique walk both)
        cases j with
        | zero =>
          have same : h = u := Option.some.inj hit
          subst u
          exact ⟨a, tail, fin, s, es, t, more, rfl, cut, first⟩
        | succ j =>
          rw [List.drop_succ_cons]
          exact ih (.next cut first) later (j := j) hit

/-- The source list starts after any owned update target. Its index
counts arguments, including those that made no reads. -/
theorem evaluatedCut {start : Row P} {entry last : Store} {records : List RowEvent}
    {lead : List Owned} {values : List Held} {k : Nat} {u : Held}
    (path : RowPrefix r start entry (withAtoms prm src act names fuel args cont) initial acc)
    (walk : Walks (Q := P) r initial (withAtoms prm src act names fuel args) (.gives last records values))
    (hit : (lead.map Held.owned ++ values)[k]? = some u) (ref : u.targets.isSome = true) :
    ∃ j a tail fin t prior after more, k = j + lead.length ∧ args.drop j = a :: tail ∧
      ArgumentCut r prm src act names fuel args cont initial acc (a :: tail) fin t prior ∧
      RowPrefix r start entry (withAtoms prm src act names fuel (a :: tail) fin) t prior ∧
      Walks (Q := P) r t (withAtom prm src act names fuel a) (.gives after more u) ∧
      RowPrefix r start entry (withAtoms prm src act names fuel tail (ArgumentTail fin u)) after
        (prior ++ more) := by
  have lower : (lead.map Held.owned).length ≤ k := by
    apply Nat.le_of_not_gt
    intro short
    rw [List.getElem?_append_left short, List.getElem?_map] at hit
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hit
    cases ref
  rw [List.getElem?_append_right lower, List.length_map] at hit
  rw [List.length_map] at lower
  obtain ⟨a, tail, fin, t, prior, after, more, split, cut, one⟩ :=
    operandCut (ArgumentCut.first (k := cont) (acc := acc)) walk hit
  exact ⟨_, a, tail, fin, t, prior, after, more, (Nat.sub_add_cancel lower).symm,
    split, cut, cut.prefix path, one, (cut.next one).prefix path⟩

private theorem typedReferenceAt {T : Type} [DecidableEq T] {tc : TypeCells T}
    {b cb : Body T} {actuals : List (Arg T)} {off k i : Nat} {x : String} {t : T}
    (typed : argsTyped tc b cb actuals off = true)
    (param : cb.params[k]? = some (x, t, BindMode.ref)) (index : i + off = k) :
    ∃ p, actuals[i]? = some (.ref p) := by
  simp only [argsTyped, Bool.and_eq_true, beq_iff_eq] at typed
  have bound := (List.getElem?_eq_some_iff.mp param).1
  have within : i < actuals.length := by
    have count := typed.1
    omega
  have test := List.all_eq_true.mp typed.2 i (List.mem_range.mpr within)
  rw [index, param] at test
  cases arg : actuals[i]? with
  | none => rw [arg] at test; cases test
  | some a =>
    cases a with
    | own l => rw [arg] at test; cases test
    | ref p => exact ⟨p, rfl⟩

/-- Use the two projections of the selected declaration and the static
event typing to locate the reference before building a RowDone. The
caller accounts for any leading operand when it supplies the index. -/
theorem passedReferenceAt {T K : Type} [DecidableEq T] {tc : TypeCells T}
    {b cb : Body T} {boundary : Boundary T K} {actuals : List (Arg T)} {off k i : Nat}
    {mk : SourcePt → List Passed → P} {target : CallTarget} {hs : List Held}
    {dest : Place} {resume : Option P} {s last : Store} {events : List RowEvent}
    {ctl : Control P} {u : Held}
    (params : target.params = boundary.params.map fun p => (p.name, p.mode))
    (body : cb.params = boundary.bodyParams)
    (typed : argsTyped tc b cb actuals off = true)
    (ran : execRow r (enterTarget mk target hs dest resume) s acc = .ok last events ctl)
    (hit : hs[k]? = some u) (ref : u.targets.isSome = true) (index : k = i + off) :
    ∃ formal p, boundary.params[k]? = some formal ∧
      cb.params[k]? = some (formal.name, formal.type, BindMode.ref) ∧
      u.base.isSome = (formal.mode == .rangeRef) ∧ actuals[i]? = some (.ref p) := by
  obtain ⟨formal, found, mode, range⟩ := enterTarget_referenceAt params ran hit ref
  have slot : cb.params[k]? = some (formal.name, formal.type, BindMode.ref) := by
    rw [body, Boundary.bodyParams, List.getElem?_map, found, Option.map_some]
    simp only [beq_eq_false_iff_ne.mpr mode, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨p, path⟩ := typedReferenceAt typed slot index.symm
  exact ⟨formal, p, found, slot, range, path⟩

/-- Align the source occurrence, its two stores, the declaration and the
event before checking the completed row. The initial prefix can include
the take of an update. The corresponding owned value shifts the argument
index without contributing to the written argument list. -/
theorem evaluatedReferenceAt {T K : Type} [DecidableEq T] {tc : TypeCells T}
    {b cb : Body T} {boundary : Boundary T K} {e : Ev T}
    {mk : SourcePt → List Passed → P} {target : CallTarget} {dest : Place} {resume : Option P}
    {start : Row P} {entry last final : Store} {records events : List RowEvent} {ctl : Control P}
    {lead : List Owned} {values : List Held} {k : Nat} {u : Held}
    (params : target.params = boundary.params.map fun p => (p.name, p.mode))
    (body : cb.params = boundary.bodyParams)
    (typed : argsTyped tc b cb (callActuals e) (callOffset e) = true)
    (offset : lead.length = callOffset e)
    (path : RowPrefix r start entry (withAtoms prm src act names fuel args
      (fun hs => enterTarget mk target (lead.map Held.owned ++ hs) dest resume)) initial acc)
    (walk : Walks (Q := P) r initial (withAtoms prm src act names fuel args) (.gives last records values))
    (ran : execRow r start entry [] = .ok final events ctl)
    (hit : (lead.map Held.owned ++ values)[k]? = some u) (ref : u.targets.isSome = true) :
    ∃ i formal p a tail fin t prior after more,
      k = i + callOffset e ∧ boundary.params[k]? = some formal ∧
      cb.params[k]? = some (formal.name, formal.type, BindMode.ref) ∧
      u.base.isSome = (formal.mode == .rangeRef) ∧ (callActuals e)[i]? = some (.ref p) ∧
      args.drop i = a :: tail ∧
      RowPrefix r start entry (withAtoms prm src act names fuel (a :: tail) fin) t prior ∧
      Walks (Q := P) r t (withAtom prm src act names fuel a) (.gives after more u) ∧
      RowPrefix r start entry (withAtoms prm src act names fuel tail (ArgumentTail fin u)) after
        (prior ++ more) ∧
      ∀ point : P, start.storeBefore r point entry (RowEvent.accesses prior).length = some t ∧
        start.storeBefore r point entry (RowEvent.accesses (prior ++ more)).length = some after := by
  obtain ⟨i, a, tail, fin, t, prior, after, more, index, occurrence, _, before, one, next⟩ :=
    evaluatedCut path walk hit ref
  rw [offset] at index
  have entered := ((CutRow.path_runs path).trans
    (walk (fun hs => enterTarget mk target (lead.map Held.owned ++ hs) dest resume) acc)).symm.trans ran
  obtain ⟨formal, p, found, slot, mode, actual⟩ :=
    passedReferenceAt params body typed entered hit ref index
  exact ⟨i, formal, p, a, tail, fin, t, prior, after, more, index, found, slot, mode, actual,
    occurrence, before, one, next, fun point =>
      ⟨before.storeBefore (point := point), next.storeBefore (point := point)⟩⟩

/-- A reference slot in the actual host declaration determines the
last event's reference and its checked snapshot, including on update.
This does not assume that the source value equals the event's value. -/
theorem referenceCut {C T : Type} [Code C P] [DecidableEq T] {d : RowDone C P T}
    {dest : Place} {writes : List Place} (hc : HostPlaces.HostCall d dest writes)
    {k : Nat} {x : String} {t : T} (param : hc.cb.params[k]? = some (x, t, BindMode.ref)) :
    let s := d.captures d.node.evs.dropLast
    ∃ i p, k = i + callOffset hc.e ∧ (callActuals hc.e)[i]? = some (.ref p) ∧
      ∃ now z, d.snapshot (argumentStart d.widths d.context s hc.e +
        (earlierAccesses d.widths d.context s.input (callActuals hc.e) i).length) = some now ∧
        RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store now (d.R.rootTy d.st.frames now)
          d.f.act s.refs p = some z ∧ RowEdit.selectionPlaced d.R.tc now (d.R.rootTy d.st.frames now) t z = true := by
  have lower : callOffset hc.e ≤ k := by
    rcases hc.kind with ⟨_, _, eq, _⟩ | ⟨p, actual, _, eq, _⟩
    · rw [eq]; exact Nat.zero_le _
    · rw [eq]
      cases k with
      | succ k => exact Nat.succ_le_succ (Nat.zero_le _)
      | zero =>
        obtain ⟨_, _, _, _, ctl⟩ := hc.control
        have checked := (stepLeaves_parts d.toRowWhole.stepChecks.2).callArgsMatch
        rw [ctl] at checked
        have last := hc.last.trans (congrArg some eq)
        simp [callArgsMatch, last, hc.body, param] at checked
  let i := k - callOffset hc.e
  have index : i + callOffset hc.e = k := Nat.sub_add_cancel lower
  obtain ⟨p, arg⟩ := typedReferenceAt hc.check.typed param index
  refine ⟨i, p, index.symm, arg, ?_⟩
  exact d.toRowWhole.referenceSource hc.last hc.callee hc.body arg (by rw [index]; exact param)

section Host

open CallProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {prog : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}
  (h : DescribePremises w permits prog env start received)
  (free : RaceFreeRuns (R.started prog start received) env)
  (d : RowDone (Started SiteCode) SourcePt R.BodyTy)
  (run : d.R = (w.realized prog env start received).run)
  {dest : Place} {writes : List Place} (hc : HostPlaces.HostCall d dest writes)
  {host : HostFn} {owned : List Owned} {waits : Bool} {next : SourcePt}
  (ctl : d.ctl = .host host owned waits dest writes next)

include h free run ctl

/-- The host is determined at execution, even without a continuation.
No prior comparison of the references is needed to identify it. -/
theorem executedHostName : w.views.name hc.f = host := by
  letI := R.bodyTypes prog
  have agree : ViewsAgree d.R.tc d.R.pr d.R.prog (R.functions prog) (R.nodeStates prog) w.views := by
    rw [run]
    exact h.ownership.views.agree
  have all := (ViewsProof.clauses agree.program).arguments
  unfold argumentsAgree at all
  have last := atLastEvent (R := d.R) all d.body d.atNode d.state hc.last
  obtain ⟨f, b, i, o, site, _, view, makes, _, named, _⟩ :=
    ViewsProof.call_view agree d.body d.atNode (List.mem_of_getLast? hc.last) last hc.callee hc.body
  obtain ⟨lookup, body, num, _⟩ := ViewsProof.viewAt_some view
  have point := d.point
  rw [run] at point
  have node : AtNode (R.functions prog) (w.realization prog) d.f.point (w.views.name d.fn) i f b :=
    ⟨by rw [num]; exact h.runs.site _ _ _ point, lookup, body⟩
  have ran := d.result
  rw [d.starts, ctl, run] at ran
  exact named.symm.trans (host_boundary (h.calls.realizes free).1 node makes (act := d.f.act) ran).1

/-- The single return-argument valuation suffices to locate the reference
slot in the body named by the last event. Apply `referenceCut` at this slot. -/
theorem executedReferenceSlot {caller : String} {offset : Nat} {target : CallTarget} {listed : List String}
    (lookup : (R.params prog).target caller offset = some target)
    (kind : target.kind = .host host listed false)
    {sig : EntrySig (R.setting prog)} {ty : (R.setting prog).Ty} {written : List (R.setting prog).Ty}
    (decl : R.declaration prog target.name = some (sig, ty, written))
    {st : State (R.setting prog)} {info : CallInfo (R.setting prog)} {v : SValuation}
    {params : List (RootEntry (R.setting prog).toRelSetting)}
    (types : info.ctx.params = sig.params.map fun p => (p.1, p.2.1))
    (good : info.argumentsFormed st = true) (ret : ReturnArgs (R.setting prog) st info v params)
    {k : Nat} {u : Held} (hit : (params.map (·.held))[k]? = some u)
    (ref : u.targets.isSome = true) :
    ∃ x t, hc.cb.params[k]? = some (x, t, BindMode.ref) := by
  obtain ⟨sig', ty', written', fn, same, defined, agree⟩ := h.declarations caller offset target lookup
  rw [decl] at same
  cases same
  have named := (executedHostName h free d run hc ctl).trans (agree.host host listed false kind).1
  have body := hc.body
  rw [run] at body
  have slots := (h.hostRead.declared caller offset target lookup host listed kind sig ty written decl fn defined).2
    hc.f hc.cb named body
  have modes := parameter_modes agree.formed types good ret
  rw [List.getElem?_map] at hit
  obtain ⟨entry, at_, rfl⟩ := Option.map_eq_some_iff.mp hit
  have param : sig.params[k]? = some (entry.name, entry.ty, true) := by
    rw [← modes, List.getElem?_map, at_, Option.map_some, ref]
  obtain ⟨rty, refer⟩ := Option.isSome_iff_exists.mp
    (EntrySig.formed_refs agree.formed _ (List.mem_of_getElem? param))
  obtain ⟨t, slot, _⟩ := slots k entry.name entry.ty rty param refer
  exact ⟨_, _, slot⟩

end Host

#print axioms executedHostName
#print axioms executedReferenceSlot
#print axioms passedReferenceAt
#print axioms evaluatedCut
#print axioms evaluatedReferenceAt
#print axioms referenceCut

end Kernel.DescribeProof.HostCalls
