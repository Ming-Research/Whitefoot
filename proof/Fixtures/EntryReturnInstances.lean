import Whitefoot.EntryReturnStatements
import Fixtures.StatementInstances
import Fixtures.EntryReturnChecks

/-!
# What the parts of `EntriesAndReturns` conclude, at real steps

`Whitefoot/EntryReturnStatements.lean` states what the parts give of an entry
and of a call's return. This fixture shows each conclusion at a step of a run
of the second whole program, whose `main` here holds a reference `r` to a
binding of its own across both calls, and whose `fill` has a postcondition:

- `EntriesDescribed`: `fill`'s first arrival meets `EntryArrival`;
- `ReturnsKeepStore`: after `fill` returned, the caller's store with the
  places of the call's row taken from the machine at `fill`'s end meets
  `CallReturned`, the parameters read what the store holds after `fill`'s last
  row, each reference one at the binding `fill` was entered with
  (`ParametersAtEntry`), and the caller reads nothing that tells its store
  from that one (`Untouched`);
- `ReturnsGiveGuarantees`: the postcondition holds at the return, and the acts
  after the call lead to the machine's next arrival;
- `InPlaceCallsDescribed`: both of these of `exit_status`, which a row of
  `main` runs in place.

At the arrival after each call every name has the place it had at the call,
`r` and what it refers to among them, and `r` is still a root of the state.

Each instance is under the valuation of its own arrival, as those of
`StatementInstances.lean`, whose reading and acts this takes.
-/

namespace EntryReturnInstances

open Kernel StatementInstances

/-! ## The program and its run -/

/-- The second whole program's `fill`, with a postcondition, and a `main` that
holds a reference across its calls. -/
def lines : List String := [
  "alias ExitStatus = std::process::ExitStatus;",
  "alias exit_status = std::process::exit_status;",
  "",
  "fn fill(values: &Array<u64, 4>, count: u64, base: u64) -> result: unit writes(values) contract {",
  "  requires count <= 4_u64;",
  "  ensures count <= 4_u64;",
  "} {",
  "  for (i in 0_u64..count) {",
  "    let v = base +wrap i;",
  "    set values^[i] = v;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: ExitStatus pure {",
  "  let values = array_filled::<u64, 4>(value: 0_u64);",
  "  let other = 7_u64;",
  "  let r = &other;",
  "  fill(values: &values, count: 4_u64, base: 3_u64);",
  "  let done = exit_status(code: 0_u8);",
  "  let seen = r^;",
  "  return done;",
  "}"]

def items : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes lines))

def source : Source := readSource (.node "program" (CTree.toTreeList items))

def code : SourceCodeK := { source, params := secondCaseParams }

def sym : Code2 := secondCaseSymOf source

/-- The binding of the reference `main` holds. -/
def heldRef : String := binderName "r" [2]

/-- The carries of the run. `SecondCaseWalk.advance` reads of the second whole
program the parameters of a point's function and the row at which a callee
returns, which this program has as that one does. -/
inductive Ran : FactsCarry → Prop
  | start : Ran (factsStart (SecondCaseWalk.spec sym) (Machine.start code))
  | step (k : FactsCarry) (m : Machine SourcePt) :
      Ran k → m ∈ nextMachines code ({} : Env).unordered k.prev → Ran (SecondCaseWalk.advance sym k m)

/-! ## What is shown of an entry and of a return -/

/-- The point at which an activation's run begins or goes on after a call, on
the way to the point `q` of a statement: the code's own points before `q`,
each with a tag, are passed by steps. -/
def startOf : Nat → SPt → SPt
  | 0, q => q
  | n + 1, q =>
    match SymCode.into sym q with
    | .step r _ => if r.tag == "" then q else startOf n r
    | _ => q

/-- Whether the hidden slots of an activation hold, at a point, what the state
there names (`Reader.SlotsHold`). -/
def slotsB (q : SourcePt) (act : ActId) (now : ArrivalAt secondCaseStateSetting) (w : SValuation)
    (to_ : State secondCaseStateSetting) : Bool :=
  slotsAgree secondCaseStateSetting to_ w now act
    (hiddenSlots secondCaseParams (secondCaseStateParams source) source sym (Code.rowAt code q act) q act)

/-- The edges from `start`, whose arrival is `a` under `v`, lead to the
machine's arrival `now` at a statement's point: every name the state there
has is where it is in the machine and holds what it holds there, and the
state covers the arrival, and the hidden slots of the activation `act` hold
what the state names. -/
def Leads (start : SPt) (a : ArrivalAt secondCaseStateSetting) (v : SValuation) (q : SourcePt)
    (act : ActId) (now : ArrivalAt secondCaseStateSetting) (to_ : State secondCaseStateSetting) : Prop :=
  ∃ b w, Way sym secondCaseDerives (fun _ _ => none) start a v (SPt.of q) b w ∧
    stateAt sym secondCaseDerives (SPt.of q) = some to_ ∧
    CoversUnder secondCaseStateSetting to_ now (placed w now) ∧
    versionsFollow secondCaseStateSetting to_ w now = true ∧ slotsB q act now w to_ = true ∧
    ∀ x ∈ namesOf to_, b.place x = now.place x ∧ ∀ z, b.place x = some z → b.store.get? z = now.store.get? z

/-- The first arrival of an activation is one `EntriesDescribed` gives. -/
def Entered (q : SourcePt) : Prop :=
  ∃ k f start sig st, Ran k ∧ readyOf k.prev = [([], f)] ∧ f.point = q ∧ SymCode.into sym start = .entry sig ∧
    EntryArrival secondCaseStateSetting sig (reading k f) ∧
    Leads start (reading k f) (valuation k f) q f.act (reading k f) st

/-- The store after the row of a frame, before its control. -/
def rowStore (k : FactsCarry) (f : Frame SourcePt) : Option Store :=
  match k.prev.strand? [] with
  | none => none
  | some st =>
    match execRow st.reach (Code.rowAt code f.point f.act) k.prev.store [] with
    | .ok s _ _ => some s
    | _ => none

/-- The activation that made a call at `p` goes on at `q`, as
`ReturnsKeepStore`, `ReturnsGiveGuarantees` and `InPlaceCallsDescribed` give:
`k0` is the carry at the call, and `k` the one whose step the return is, so
that `k.prev` is the machine at the callee's end where a body ran, and at the
call where a row made it in place. `ended` is the store after the row executed
there. -/
def Returned (p q : SourcePt) : Prop :=
  ∃ (k0 k : FactsCarry) (m : Machine SourcePt) (f f' : Frame SourcePt)
    (start : SPt) (before after : List (Act secondCaseStateSetting)) (info : CallInfo secondCaseStateSetting)
    (st to_ : State secondCaseStateSetting) (a1 a2 b : ArrivalAt secondCaseStateSetting) (v1 v2 w : SValuation)
    (params : List (RootEntry secondCaseStateSetting.toRelSetting))
    (result : RootEntry secondCaseStateSetting.toRelSetting) (ended : Store),
    Ran k0 ∧ Ran k ∧ m ∈ nextMachines code ({} : Env).unordered k.prev ∧
    readyOf k0.prev = [([], f)] ∧ readyOf m = [([], f')] ∧ f.point = p ∧ f'.point = q ∧ f.act = f'.act ∧
    SymCode.into sym start = .continuation (SPt.of p) before info after ∧
    stateAt sym secondCaseDerives (SPt.of p) = some st ∧
    TakenUnder st before (reading k0 f) (valuation k0 f) a1 v1 ∧
    -- What the call did to the store.
    CallReturned secondCaseStateSetting (st.applyAll before) info v1 a1 a2 params result ∧
    ReturnArgs secondCaseStateSetting (st.applyAll before) info v1 params ∧
    rowStore k ((calleeOf k f.act).getD f) = some ended ∧
    (∀ e ∈ params, ∀ p ∈ heldPlaces e.held, a2.store.get? p = ended.get? p) ∧
    (∀ g, calleeOf k f.act = some g → ParametersAtEntry g.act params) ∧
    Untouched secondCaseStateSetting (callContinuation secondCaseStateSetting (st.applyAll before) info) v2 a2
      { a2 with store := if (calleeOf k f.act).isSome then ended else a1.store } ∧
    -- What it gives the caller, and how the caller goes on.
    ResultEntry secondCaseStateSetting info result ∧
    PostconditionsAtReturn secondCaseStateSetting info
      (returnFrame secondCaseStateSetting params result a1.store a2.store a2.history) ∧
    InvariantsAtReturn secondCaseStateSetting info
      (returnFrame secondCaseStateSetting params result a1.store a2.store a2.history) ∧
    FromCall (st.applyAll before) info a1 a2 result.held (· = placed v1 a1) v2 ∧
    TakenUnder (callContinuation secondCaseStateSetting (st.applyAll before) info) after a2 v2 b w ∧
    Leads start b (placed w b) q f.act (reading (SecondCaseWalk.advance sym k m) f') to_ ∧
    -- Every name is where it was, the held reference among them.
    (∀ x ∈ namesOf st ++ namesOf to_,
      (reading (SecondCaseWalk.advance sym k m) f').place x = (reading k0 f).place x) ∧
    heldRef ∈ st.roots.map (·.1) ∧ heldRef ∈ to_.roots.map (·.1)

/-! ## The check -/

/-- Where a return's clauses read each parameter: at the binding of the
callee that keeps what it was passed. A call made in place has no activation,
and its parameters are given the caller's. -/
def rootsOf (k : FactsCarry) (act : ActId) (x : String) : Root :=
  match calleeOf k act with
  | some g => .binding g.act (entryName x)
  | none => .binding act x

/-- The callee's parameters at a return, each with what the state gives its
argument. -/
def paramsOf (st : State secondCaseStateSetting) (info : CallInfo secondCaseStateSetting) (v : SValuation)
    (rootOf : String → Root) : List (RootEntry secondCaseStateSetting.toRelSetting) :=
  info.ctx.params.filterMap fun (x, ty) =>
    (((info.values ++ info.refs).lookup x).bind fun y => contentIn (evalAll secondCaseStateSetting v st) (st.canon y)).map
      fun held => { name := x, root := rootOf x, held, ty }

theorem paramsOf_root {st : State secondCaseStateSetting} {info : CallInfo secondCaseStateSetting} {v : SValuation}
    {rootOf : String → Root} {e : RootEntry secondCaseStateSetting.toRelSetting}
    (h : e ∈ paramsOf st info v rootOf) : e.root = rootOf e.name := by
  obtain ⟨⟨x, ty⟩, _, h⟩ := List.mem_filterMap.mp h
  obtain ⟨held, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- Whether two stores hold the same where the parameters lead. -/
def paramsRead (params : List (RootEntry secondCaseStateSetting.toRelSetting)) (s t : Store) : Bool :=
  params.all fun e => (heldPlaces e.held).all fun p => sameHeld (s.get? p) (t.get? p)

theorem paramsRead_sound {params : List (RootEntry secondCaseStateSetting.toRelSetting)} {s t : Store}
    (h : paramsRead params s t = true) : ∀ e ∈ params, ∀ p ∈ heldPlaces e.held, s.get? p = t.get? p :=
  fun e he p hp => sameHeld_eq (List.all_eq_true.mp (List.all_eq_true.mp h e he) p hp)

def leadsB (start : SPt) (a : ArrivalAt secondCaseStateSetting) (v later : SValuation) (q : SourcePt)
    (act : ActId) (now : ArrivalAt secondCaseStateSetting) (to_ : State secondCaseStateSetting) : Bool :=
  (reach sym secondCaseDerives (fun _ _ => none) none later start a v 6 (SPt.of q)).any fun (b, w) =>
    coversB to_ now w && (versionsFollow secondCaseStateSetting to_ w now && (slotsB q act now w to_ &&
      (namesOf to_).all fun x => decide (b.place x = now.place x) &&
        (b.place x).all fun z => sameHeld (b.store.get? z) (now.store.get? z)))

theorem leadsB_sound {start : SPt} {a : ArrivalAt secondCaseStateSetting} {v later : SValuation} {q : SourcePt}
    {act : ActId} {now : ArrivalAt secondCaseStateSetting} {to_ : State secondCaseStateSetting}
    (at_ : stateAt sym secondCaseDerives (SPt.of q) = some to_) (h : leadsB start a v later q act now to_ = true) :
    Leads start a v q act now to_ := by
  obtain ⟨⟨b, w⟩, way, h⟩ := any_some h
  simp only [Bool.and_eq_true] at h
  obtain ⟨cov, follow, slots, same⟩ := h
  refine ⟨b, w, reach_sound noConstants way, at_, coversB_sound cov, follow, slots, fun y hy => ?_⟩
  have e := List.all_eq_true.mp same y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  refine ⟨e.1, fun z hz => ?_⟩
  have e2 := e.2
  rw [hz, Option.all_some] at e2
  exact sameHeld_eq e2

def enteredB (k : FactsCarry) (f : Frame SourcePt) : Bool :=
  match SymCode.into sym (startOf 6 (SPt.of f.point)), stateAt sym secondCaseDerives (SPt.of f.point) with
  | .entry sig, some st => entryB sig (reading k f) &&
      leadsB (startOf 6 (SPt.of f.point)) (reading k f) (valuation k f) (valuation k f) f.point f.act (reading k f) st
  | _, _ => false

theorem enteredB_sound {k : FactsCarry} {f : Frame SourcePt} (ran : Ran k) (ready : readyOf k.prev = [([], f)])
    (h : enteredB k f = true) : Entered f.point := by
  unfold enteredB at h
  split at h
  · rename_i sig st into at_
    simp only [Bool.and_eq_true] at h
    exact ⟨k, f, _, sig, st, ran, ready, rfl, into, entryB_sound noConstants h.1, leadsB_sound at_ h.2⟩
  · cases h

/-- The checks of a return once its arguments are evaluated: `t` is the store
of the machine the row's places are taken from, `ended` the one after the last
row, `r` the callee's result and `now` the machine's arrival after the call. -/
def goesOnFrom (st1 to_ : State secondCaseStateSetting) (info : CallInfo secondCaseStateSetting)
    (after : List (Act secondCaseStateSetting)) (a1 : ArrivalAt secondCaseStateSetting) (v1 : SValuation)
    (t t' ended : Store) (rootOf : String → Root) (r : Owned) (act : ActId) (later : SValuation)
    (start : SPt) (q : SourcePt) (now : ArrivalAt secondCaseStateSetting) : Bool :=
  (takenFrom t (writtenPlaces st1 info v1 a1.store) a1.store).any fun s2 =>
    let a2 := { a1 with store := s2 }
    let v2 := placed ((renewed st1 v1 later).supply [(info.result, some (.owned r))]) a2
    let next := callContinuation secondCaseStateSetting st1 info
    let params := paramsOf st1 info v1 rootOf
    let result := { name := info.contract.result, root := .binding act info.contract.result, held := .owned r,
                    ty := info.resultTy }
    let frame := returnFrame secondCaseStateSetting params result a1.store a2.store a2.history
    returnedB st1 info v1 a1 a2 params result && (argsB st1 info v1 params && (paramsRead params a2.store ended &&
      (untouchedB secondCaseStateSetting next v2 a2 { a2 with store := t' } &&
      (secondCaseStateSetting.typed r info.resultTy &&
      ((info.contract.ensures.all fun e => decideStated secondCaseStateSetting.toRelSetting frame
          (e.atResult info.contract.result).1) &&
      ((info.carriedPosts.all (decideStated secondCaseStateSetting.toRelSetting frame)) &&
      (coversB st1 a1 v1 && (keepsB st1 (placed v1 a1) v2 &&
      (sameHeld (contentIn (evalAll secondCaseStateSetting v2 next) info.result) (some (.owned r)) &&
      (inputsB st1 info a2 v2 &&
      (takeActs later next after a2 v2).any fun (b, w) =>
        leadsB start b (placed w b) later q act now to_))))))))))

/-- `t` is the store the places the call writes are taken from. -/
def returnB (t : Store) (k0 k : FactsCarry) (m : Machine SourcePt) (f f' : Frame SourcePt) : Bool :=
  let k' := SecondCaseWalk.advance sym k m
  match SymCode.into sym (startOf 6 (SPt.of f'.point)), stateAt sym secondCaseDerives (SPt.of f.point),
    stateAt sym secondCaseDerives (SPt.of f'.point) with
  | .continuation r before info after, some st, some to_ =>
    decide (r = SPt.of f.point) &&
      ((takeActs (valuation k' f') st before (reading k0 f) (valuation k0 f)).any fun (a1, v1) =>
      ((argsOf (st.applyAll before) v1 info).bind (returnedBy k f.act info.callee)).any fun x =>
      (rowStore k ((calleeOf k f.act).getD f)).any fun ended =>
        goesOnFrom (st.applyAll before) to_ info after a1 v1 t
          (if (calleeOf k f.act).isSome then ended else a1.store) ended (rootsOf k f.act) x f.act (valuation k' f')
          (startOf 6 (SPt.of f'.point)) f'.point (reading k' f')) &&
      (((namesOf st ++ namesOf to_).all fun x => decide ((reading k' f').place x = (reading k0 f).place x)) &&
        ((st.roots.map (·.1)).contains heldRef && (to_.roots.map (·.1)).contains heldRef))
  | _, _, _ => false

theorem returnB_sound {t : Store} {k0 k : FactsCarry} {m : Machine SourcePt} {f f' : Frame SourcePt} (ran0 : Ran k0)
    (ran : Ran k) (next : m ∈ nextMachines code ({} : Env).unordered k.prev) (ready : readyOf k0.prev = [([], f)])
    (ready' : readyOf m = [([], f')]) (act : f.act = f'.act) (h : returnB t k0 k m f f' = true) :
    Returned f.point f'.point := by
  unfold returnB at h
  dsimp only at h
  split at h
  · rename_i r before info after st to_ into at_ at_to
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h⟩, places, live, live'⟩ := h
    obtain ⟨⟨a1, v1⟩, taken, h⟩ := any_some h
    obtain ⟨x, _, h⟩ := any_some h
    obtain ⟨ended, ran', h⟩ := any_some h
    unfold goesOnFrom at h
    obtain ⟨s2, moved, h⟩ := any_some h
    simp only [Bool.and_eq_true] at h
    obtain ⟨returned, args, reads, settled, typed, posts, invs, cov1, keeps, value, inputs, h⟩ := h
    obtain ⟨⟨b, w⟩, taken', h⟩ := any_some h
    refine ⟨k0, k, m, f, f', _, before, after, info, st, to_, a1, _, b, v1, _, w, _, _, ended, ran0, ran, next, ready,
      ready',
      rfl, rfl, act, into, at_, takeActs_sound noConstants taken, returnedB_sound noConstants moved returned,
      argsB_sound args, ran', paramsRead_sound reads,
      fun g hg e he _ => by rw [paramsOf_root he]; simp only [rootsOf, hg], ⟨settled, ?_⟩,
      ⟨rfl, rfl, x, rfl, typed⟩, fun e he => ?_, fun s hs => ?_,
      ⟨⟨_, rfl, coversB_sound cov1, keepsB_sound keeps⟩, sameHeld_eq value, inputsB_sound inputs⟩,
      takeActs_sound noConstants taken', leadsB_sound at_to h, fun y hy => ?_,
      List.contains_iff_mem.mp live, List.contains_iff_mem.mp live'⟩
    · intro y _ _ hy
      rw [noConstants y] at hy
      cases hy
    · have holds := decideStated_holds (List.all_eq_true.mp posts e he)
      generalize e.atResult info.contract.result = clause at holds ⊢
      obtain ⟨s, tag⟩ := clause
      cases tag with
      | none => exact holds
      | some _ => exact fun _ => holds
    · exact decideStated_holds (List.all_eq_true.mp invs s hs)
    · exact of_decide_eq_true (List.all_eq_true.mp places y hy)
  · cases h

/-! ## The run -/

/-- An entry at a point, or the return of the call made at one to another. -/
abbrev Seen := Option SourcePt × SourcePt

def Shown : Seen → Prop
  | (none, q) => Entered q
  | (some p, q) => Returned p q

/-- What is seen of the step from `k` to `m`: the first arrival of an
activation, or the arrival of one after a call, whose places written are taken
from the store `from_` gives of the carries at the call and before the step. -/
def seenAt (from_ : FactsCarry → FactsCarry → Store) (lasts : List (ActId × FactsCarry))
    (k : FactsCarry) (m : Machine SourcePt) : List (Seen × Bool) :=
  match atPoint m with
  | none => []
  | some f' =>
    match lasts.lookup f'.act with
    | none => [((none, f'.point), enteredB (SecondCaseWalk.advance sym k m) f')]
    | some k0 =>
      match atPoint k0.prev, SymCode.into sym (startOf 6 (SPt.of f'.point)) with
      | some f, .continuation .. => [((some f.point, f'.point), decide (f.act = f'.act) &&
          returnB (from_ k0 k) k0 k m f f')]
      | _, _ => []

def seen (from_ : FactsCarry → FactsCarry → Store) : Nat → FactsCarry → List (ActId × FactsCarry) → List (Seen × Bool)
  | 0, _, _ => []
  | n + 1, k, lasts =>
    match nextMachines code ({} : Env).unordered k.prev with
    | [m] => seenAt from_ (lastsAt lasts k) k m ++ seen from_ n (SecondCaseWalk.advance sym k m) (lastsAt lasts k)
    | _ => []

theorem advance_prev (k : FactsCarry) (m : Machine SourcePt) : (SecondCaseWalk.advance sym k m).prev = m := rfl

theorem seen_shown {from_ : FactsCarry → FactsCarry → Store} :
    ∀ (n : Nat) (k : FactsCarry) (lasts : List (ActId × FactsCarry)), Ran k → (∀ x ∈ lasts, Ran x.2) →
      ∀ s : Seen, (s, true) ∈ seen from_ n k lasts → Shown s
  | 0, _, _, _, _, _, h => by simp [seen] at h
  | n + 1, k, lasts, ran, before, s, h => by
    have before' : ∀ x ∈ lastsAt lasts k, Ran x.2 := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hx
        obtain ⟨_, _, rfl⟩ := hx
        exact ran
      · exact before x hx
    rw [seen] at h
    split at h
    · rename_i m next
      have next' : m ∈ nextMachines code ({} : Env).unordered k.prev := by
        rw [next]
        exact List.mem_singleton.mpr rfl
      rcases List.mem_append.mp h with h | h
      · unfold seenAt at h
        split at h
        · cases h
        · rename_i f' ready'
          split at h
          · simp only [List.mem_singleton, Prod.mk.injEq] at h
            obtain ⟨rfl, ok⟩ := h
            exact enteredB_sound (.step k m ran next') (atPoint_ready ready') ok.symm
          · rename_i k0 found
            split at h
            · rename_i f _ _ _ _ ready _
              simp only [List.mem_singleton, Prod.mk.injEq] at h
              obtain ⟨rfl, ok⟩ := h
              have ok := ok.symm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
              obtain ⟨_, hk⟩ := lookup_mem found
              exact returnB_sound (before' _ hk) ran next' (atPoint_ready ready) (atPoint_ready ready') ok.1 ok.2
            · cases h
      · exact seen_shown n _ _ (.step k m ran next') before' s h
    · cases h

/-- A bound on the steps of the run, which the end of `main` comes before: its
one loop goes round four times, and the second whole program, which has two
such loops, takes 86. -/
def runSteps : Nat := 86

/-- The run's entries and returns with the places written taken so. -/
def seenFrom (from_ : FactsCarry → FactsCarry → Store) : List (Seen × Bool) :=
  seen from_ runSteps (factsStart (SecondCaseWalk.spec sym) (Machine.start code)) []

/-- The places a call writes are taken from the machine that returns. -/
def shown : List (Seen × Bool) := seenFrom fun _ k => k.prev.store

/-- The entry of `fill`, its return, and the return of `exit_status`, each by
its function and statement. `fill`'s call stands alone, so it returns to a row
of its own statement, which releases the result (`discardPhase`). -/
def wanted : List (Option (String × SPos) × String × SPos) :=
  [(none, "fill", [0]), (some ("main", [3]), "main", [3]), (some ("main", [4]), "main", [5])]

def named (s : Seen) : Option (String × SPos) × String × SPos :=
  (s.1.map fun p => (p.fn, p.pos), s.2.fn, s.2.pos)

#guard shown.map (fun s => (named s.1, s.2)) == wanted.map (·, true)

-- With what `fill` wrote left out of the caller's store, its return is refused.
#guard (seenFrom fun k0 _ => k0.prev.store).map (·.2) == [true, false, true]

theorem shown_pass : (shown.all (·.2) && wanted.all fun x => shown.any fun s => decide (named s.1 = x)) = true := by
  decide +kernel

/-- Each part's conclusion holds at a real step: `EntriesDescribed` at the
first, `ReturnsKeepStore` and `ReturnsGiveGuarantees` at the second, and
`InPlaceCallsDescribed` at the third. -/
theorem parts_shown : ∀ x ∈ wanted, ∃ s : Seen, named s = x ∧ Shown s := by
  intro x hx
  obtain ⟨all, each⟩ := Bool.and_eq_true_iff.mp shown_pass
  obtain ⟨⟨s, ok⟩, hs, at_⟩ := List.any_eq_true.mp (List.all_eq_true.mp each x hx)
  obtain rfl : ok = true := List.all_eq_true.mp all _ hs
  exact ⟨s, of_decide_eq_true at_, seen_shown runSteps _ [] .start (fun _ h => by cases h) s hs⟩

end EntryReturnInstances
