import Fixtures.EdgesTaken
import Whitefoot.DescribeProof.Forms.Owned

/-!
# The edge that binds a new handle, under every valuation

`EdgesTaken.lean` takes the acts of an edge under the valuation of one arrival.
That did not show that no run could take the edge of an object's creation or of
a share: its act `.own` leaves the content of the handle open, and the
declaration after it holds of the handle the row made alone. Here the two acts
are taken in a run (`ActsTaken`), so under every valuation admitted before them,
whatever those are (`Made.taken_sound`). What is decided at the machine is
that both acts are taken with the handle this row left there, which the store
then holds, and that a value of another type is refused.
-/

namespace ObjectEdges

open Kernel Fixture FormsProof StatementInstances EdgesTaken

variable {σ : StateSetting}

/-- The two acts of an edge that bind a handle, at the arrival they are taken
from: the state before them, their names, the content the machine's row left at
the root's place, and the valuation there. -/
structure Made (σ : StateSetting) where
  st : State σ
  name : String
  ty : σ.Ty
  y : String
  root : String
  ver : String
  handle : Held
  a : ArrivalAt σ
  v : SValuation

def Made.acts (x : Made σ) : List (Act σ) := [.own x.name x.ty, .declare x.y x.root x.name x.ver]

/-- The state after the value of its own is made. -/
def Made.named (x : Made σ) : State σ := x.st.perform (.own x.name x.ty)

/-- The valuation in which that value is the machine's handle. -/
def Made.known (x : Made σ) : SValuation := x.v.supply [(x.name, some x.handle)]

/-- What the declaration leaves, where it is taken with that handle. -/
def Made.after [DecidableEq σ.Ty] (x : Made σ) : Option (ArrivalAt σ) :=
  takeAct (fun _ _ _ h => h) x.v x.named x.known x.a (.declare x.y x.root x.name x.ver)

/-- Whether the two acts are taken with the machine's handle, which the store
after them then holds at the root's place. -/
def Made.taken [DecidableEq σ.Ty] (x : Made σ) : Bool :=
  (Act.own x.name x.ty).formedIn x.st && typedHeld σ x.handle x.ty &&
    sameHeld (contentIn (evalAll σ x.known x.named) (x.named.canon x.name)) (some x.handle) &&
    x.after.any fun b => sameHeld ((b.place x.root).bind b.store.get?) (some x.handle)

/-- A run takes both acts, whatever valuations it admitted before them. -/
theorem Made.taken_sound [DecidableEq σ.Ty] (constants : ∀ x, σ.constant x = none) {x : Made σ}
    (h : x.taken = true) (prior : SValuation → Prop) :
    ∃ b out, ActsTaken σ x.st x.acts x.a b prior out ∧ (b.place x.root).bind b.store.get? = some x.handle := by
  simp only [Made.taken, Bool.and_eq_true] at h
  obtain ⟨⟨⟨formed, typed⟩, content⟩, taken⟩ := h
  cases after : x.after with
  | none => rw [after] at taken; cases taken
  | some b =>
    rw [after] at taken
    refine ⟨b, _, (taken_own formed typed x.a prior).append (taken_one fun v from_ _ => ⟨[], fun _ _ => rfl, ?_⟩),
      sameHeld_eq taken⟩
    have same : contentIn (evalAll σ (v.supply []) x.named) (x.named.canon x.name) =
        contentIn (evalAll σ x.known x.named) (x.named.canon x.name) := by
      rw [StateProof.evalAll_supply v x.named [] fun _ _ => rfl, sameHeld_eq content]
      exact own_known formed from_
    obtain ⟨p, place, put, entry, took, others, kept, free, fits, history⟩ := takeAct_sound constants after
    exact ⟨p, place, by rw [← same] at put; exact put, entry, took, others, kept, free, fits,
      by rw [← same] at history; exact history⟩

/-! ## At a machine -/

/-- The two acts at the step strand `s` makes from the machine of `k`, `later`
being the carries after it. -/
def madeAt (s : StrandId) (k : FactsCarry) (later : List FactsCarry) : Option (Made firstCaseStateSetting) := do
  let (_, f, a, v) ← readyAt firstCaseFactsSpec s k
  let m1 ← stepBy firstCaseCode {} k.prev s
  let st1 ← m1.strand? s
  let g ← st1.goesOn
  let next ← later.findSome? fun k' => (readyAt firstCaseFactsSpec s k').bind fun (_, h, _, w) =>
    if h.act == f.act then some w else none
  let fn ← firstCaseSource.fn? f.point.fn
  let e ← (symEdgesOf firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) firstCaseSource fn f.point).find?
    fun e => e.dst == g.point && e.call.isNone && e.exit.isNone
  let st0 ← stateAt firstCaseSym firstCaseDerives (SPt.of f.point)
  let i ← e.acts.findIdx? fun | .own .. => true | _ => false
  match e.acts.drop i with
  | .own name ty :: .declare y root x ver :: _ =>
    guard (x == name)
    let (a, v) ← takeActs next st0 (e.acts.take i) a v
    let handle ← (a.place root).bind m1.store.get?
    return { st := st0.applyAll (e.acts.take i), name, ty, y, root, ver, handle, a, v }
  | _ => none

/-- The two acts at each step of a strand of the first case's run from a point. -/
def made (s : StrandId) (fn : String) (pos : SPos) (phase : Nat) : List (Option (Made firstCaseStateSetting)) :=
  let run := RowActsInstances.Guard.carried
  (List.range run.length).filterMap fun i =>
    match run.drop i with
    | k :: k' :: rest =>
      match k.prev.strand? s, k'.prev.strand? s with
      | some st, some st' =>
        if st.steps != st'.steps && st.pending.isEmpty &&
            (st.frames.head?.any fun f => f.point == { fn, pos, phase }) then some (madeAt s k (k' :: rest))
        else none
      | _, _ => none
    | _ => none

/-- Whether a step's two acts are taken, with the handle `change` makes of the
machine's. -/
def takenWith (change : Held → Held) (x : Option (Made firstCaseStateSetting)) : Bool :=
  x.any fun x => ({ x with handle := change x.handle } : Made firstCaseStateSetting).taken

/-- A value that is no handle. -/
def word : Held := .owned (.int 64 false 9)

-- `let cell = shared_new::<u64>(value: 0_u64);`, a creation.
#guard (made [] "main" [0] 0).map (takenWith id) == [true]
-- `let handle = shared_share::<u64>(shared: &cell);`, a share.
#guard (made [] "main" [1, 0, 0] 0).map (takenWith id) == [true]
-- A value of another type is refused at both.
#guard (made [] "main" [0] 0).map (takenWith fun _ => word) == [false]
#guard (made [] "main" [1, 0, 0] 0).map (takenWith fun _ => word) == [false]

end ObjectEdges
