module

public import Whitefoot.OwnProofs.MemberRows
public import Whitefoot.OwnProofs.WaitingKept
public import Whitefoot.Prelude.Supplied

/-!
# A caller below a supplied definition

The caller has a node. Only the declaration, activation and saved return
places of the frame above it enter the waiting judgment. In particular
the contents reached through a written parameter can change.
-/

@[expose] public section


namespace CalleeNames
open Kernel

open WaitingKept in
/-- A waiting caller needs only the saved references of written parameters
from the activation above it. Its declaration may have no nodes. Changing
the contents of the caller's window is allowed. -/
theorem waits_of_saved {T : Type} [DecidableEq T] {s t : Store} {act upper : ActId}
    {prog : OwnProgram T} {pr : Nat → Nat → Query T → Bool} {tc : TypeCells T} {fn r fa : Nat}
    {dests : List Place} {b ba : Body T} {a : AState T} (body : prog[fn]? = some b)
    (above : prog[fa]? = some ba) (state : (analyzeBody tc (pr fn) b).pass.ins[r]? = some (some a))
    (same : SameMachine s t act)
    (holders : ∀ z ∈ a.holders, z.invalid = none → t.root? (.binding act z.name) = s.root? (.binding act z.name))
    (saved : ∀ e ∈ ba.row, e.cat = .writes →
      t.root? (.binding upper (entryName e.path.param)) = s.root? (.binding upper (entryName e.path.param)))
    {edge : Option WaitEdge} (old : waitsHeld tc prog pr s fn r act fa upper dests edge = true) :
    waitsHeld tc prog pr t fn r act fa upper dests edge = true := by
  have narrow : ∀ part : Body T, (∀ e ∈ part.row, e ∈ ba.row) →
      WritesNarrow (writeEntryPlaces s part upper) (writeEntryPlaces t part upper) := by
    intro part sub q hq
    obtain ⟨e, he, hw, mem⟩ := written_entry hq
    rw [saved e (sub e he) hw] at mem
    refine ⟨q, List.mem_flatMap.mpr ⟨e, he, ?_⟩, ov_covers_refl q⟩
    simpa only [hw, beq_self_eq_true, ↓reduceIte] using mem
  exact waits_same body above state same holders (narrow ba fun _ h => h)
    (narrow (ba.structuralRow tc) fun _ h => (List.mem_filter.mp h).1) old

end CalleeNames

namespace Kernel

/-- Read the formal at the executing call or update, and the actual at
the entry in its push control. The binding proof relates those indices.
A resume point alone cannot supply either end of this edge. -/
def WaitEdge.incoming {P T : Type} (prog : OwnProgram T) (points : NodeMap P T)
    (caller : P) (ctl : Control P) : Option WaitEdge := do
  let .call entry _ _ _ := ctl | none
  let (fn, j) ← points.node caller
  let body ← prog[fn]?
  let node ← body.nodes[j]?
  let actual ← points.entryFunction entry
  match node.evs.getLast? with
  | some (.call formal _ _ _ false) | some (.update _ formal _ _) =>
    some ⟨j, formal, actual⟩
  | _ => none

namespace InOrder

/-- The member projection changes the continuation of a call that
finishes a member. The incoming edge still reads the original node
and the same entry, independently of that saved continuation. -/
theorem incoming_push {P T : Type} (prog : OwnProgram T) (points : NodeMap P T)
    (caller entry resume : P) (args : List (String × Held)) (dests : List Place)
    (saved : Option (ActId × List (Frame P))) :
    let push := Control.call entry args dests resume
    WaitEdge.incoming prog (nodes points) (.own caller) (control caller saved push) =
      WaitEdge.incoming prog points caller push ∧
    ∀ a fs, WaitEdge.incoming prog (nodes points) (.member caller a fs) (control caller saved push) =
      WaitEdge.incoming prog points caller push :=
  ⟨rfl, fun _ _ => rfl⟩

end InOrder
end Kernel

namespace Kernel.SuppliedWaiting
open StoreEdits WaitingKept

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {s t : Store} {rt : Root → Option T}
  {k : Limits} {a : AState T} {b ba : Body T} {act upper : ActId}

/-- A saved destination retains its type, filled slot and last-part check.
The type map here is the caller suffix's map, common to the two stores. -/
theorem position (edits : Chain k tc rt s t) {q : Place} {u : T} (kept : k.kept q)
    (old : pendingPosition tc s rt u q = true) : pendingPosition tc t rt u q = true := by
  simp only [pendingPosition, Bool.and_eq_true] at old ⊢
  rw [edits.filled kept, edits.last kept]
  exact ⟨edits.typed kept old.1, old.2⟩

/-- The part of caller preservation that needs only the root footprint.
It applies both to a chain of edits and to a concrete pair of stores. -/
theorem waits {fixed : Root → Prop} {dests : List Place}
    {prog : OwnProgram T} {pr : Nat → Nat → Query T → Bool} {fn r fa : Nat}
    (body : prog[fn]? = some b) (above : prog[fa]? = some ba)
    (state : (analyzeBody tc (pr fn) b).pass.ins[r]? = some (some a))
    (footprint : ∀ x, fixed x → t.root? x = s.root? x)
    (names : ∀ x, machineName x = true → fixed (.binding act x))
    (refs : ∀ z ∈ a.holders, z.invalid = none → fixed (.binding act z.name))
    (entries : ∀ e ∈ ba.row, e.cat = .writes → fixed (.binding upper (entryName e.path.param)))
    {edge : Option WaitEdge} (old : waitsHeld tc prog pr s fn r act fa upper dests edge = true) :
    waitsHeld tc prog pr t fn r act fa upper dests edge = true :=
  CalleeNames.waits_of_saved body above state (fun x h => footprint _ (names x h))
    (fun z mem valid => footprint _ (refs z mem valid))
    (fun e mem hw => footprint _ (entries e mem hw)) old

/-- Transport a waiting edge across a private row using the declaration
of the actual upper frame. The node and both declarations are fixed by
the input frames, including for an indirect call. -/
theorem waitsAt {C P : Type} {R : SeqRun C P T} {m n : Machine P} {g f : Frame P}
    {fn r fa : Nat} {edge : Option WaitEdge}
    (point : R.nodeOf g.point = some (fn, r)) (target : R.nodeOf.functionAt f.point = some fa)
    (body : R.prog[fn]? = some b) (above : R.prog[fa]? = some ba)
    (state : (analyzeBody R.tc (R.pr fn) b).pass.ins[r]? = some (some a))
    (same : SameMachine m.store n.store g.act)
    (holders : ∀ z ∈ a.holders, z.invalid = none →
      n.store.root? (.binding g.act z.name) = m.store.root? (.binding g.act z.name))
    (saved : ∀ e ∈ ba.row, e.cat = .writes →
      n.store.root? (.binding f.act (entryName e.path.param)) =
        m.store.root? (.binding f.act (entryName e.path.param)))
    (old : R.WaitsHeldAt m g f edge) : R.WaitsHeldAt n g f edge := by
  obtain ⟨fn', r', fa', atCaller, atUpper, held⟩ := old
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans atCaller))
  obtain rfl := Option.some.inj (target.symm.trans atUpper)
  exact ⟨_, _, _, point, target, CalleeNames.waits_of_saved body above state same holders saved held⟩

private theorem holderRoots {val : Valuation} {tr tr' : History} {L L' : List Place}
    {rt' : Root → Option T} (edits : WaitingKept.Carries k tc val rt rt' s t tr tr' b act a L L') :
    ∀ z ∈ a.holders, z.invalid = none → k.still (.binding act z.name) := by
  intro z mem valid
  obtain ⟨_, known, _⟩ := edits.known z mem valid
  obtain ⟨u, decl⟩ := RowEditClass.qualified_ref known.2.2.2.2.1
  exact edits.still _ (edits.ref_dead (.inl ⟨u, decl⟩))

/-- Transport the caller conditions through ordered edits. The incoming
frame facts describe selections and ownership. Only written parameters
of the upper declaration need protected entry copies. -/
theorem caller {val : Valuation} {tr tr' : History} {L L' dests : List Place}
    {prog : OwnProgram T} {pr : Nat → Nat → Query T → Bool} {fn r fa : Nat}
    (body : prog[fn]? = some b) (above : prog[fa]? = some ba)
    (state : (analyzeBody tc (pr fn) b).pass.ins[r]? = some (some a))
    (edits : WaitingKept.Carries k tc val rt rt s t tr tr' b act a L L')
    (protectedEntries : ∀ e ∈ ba.row, e.cat = .writes →
      k.still (.binding upper (entryName e.path.param)))
    (destinations : ∀ q ∈ dests, k.kept q)
    (before : frameAgrees tc val s tr rt b act L [] a = true)
    {edge : Option WaitEdge} (waiting : waitsHeld tc prog pr s fn r act fa upper dests edge = true)
    (ready : ∀ (i : Nat) q, dests[i]? = some q → ∃ u, ba.results[i]? = some u ∧ pendingPosition tc s rt u q = true)
    (away : ∀ z ∈ a.holders, z.invalid = none → ∀ x, s.root? (.binding act z.name) = some x →
      L'.all (fun d => !x.selectsInside d) = true) :
    frameAgrees tc val t tr' rt b act L' [] a = true ∧
    waitsHeld tc prog pr t fn r act fa upper dests edge = true ∧
    (∀ (i : Nat) q, dests[i]? = some q → ∃ u, ba.results[i]? = some u ∧ pendingPosition tc t rt u q = true) ∧
    (∀ z ∈ a.holders, z.invalid = none → ∀ x, t.root? (.binding act z.name) = some x →
      L'.all (fun d => !x.selectsInside d) = true) := by
  have holders := holderRoots edits
  refine ⟨edits.agrees before, waits (fixed := k.still) body above state (fun _ h => edits.chain.root h)
    (fun x h => edits.still x (edits.machine x h)) holders protectedEntries waiting, ?_, ?_⟩
  · intro i q atDest
    obtain ⟨u, result, old⟩ := ready i q atDest
    exact ⟨u, result, position edits.chain (destinations q (List.mem_of_getElem? atDest)) old⟩
  · intro z mem valid x got
    rw [edits.chain.root (holders z mem valid)] at got
    exact away z mem valid x got

/-- Keep a suspended caller during a private edit with unchanged holes.
The frame uses the full stack. The saved destinations use only the
caller suffix, whose type map is unaffected by the private edit. -/
theorem callerAt {C P : Type} [Code C P] {R : SeqRun C P T} {m n : Machine P}
    {g f : Frame P} {frames rest : List (Frame P)} {holes : List Place} {edge : Option WaitEdge}
    {suffix : Limits} {fa : Nat}
    (target : R.nodeOf.functionAt f.point = some fa) (above : R.prog[fa]? = some ba)
    (edits : ∀ fn r body state, R.nodeOf g.point = some (fn, r) → R.prog[fn]? = some body →
      R.stateAt fn r = some state →
      WaitingKept.Carries k R.tc (R.val m g) (R.rootTy frames m.store) (R.rootTy frames n.store)
        m.store n.store m.trace n.trace body g.act state holes holes)
    (copies : ∀ e ∈ ba.row, e.cat = .writes → k.still (.binding f.act (entryName e.path.param)))
    (chain : Chain suffix R.tc (R.rootTy (g :: rest) m.store) m.store n.store)
    (types : R.rootTy (g :: rest) n.store = R.rootTy (g :: rest) m.store)
    (kept : ∀ q ∈ f.dests, suffix.kept q)
    (frame : R.FrameAgreesAt m frames g holes []) (waiting : R.WaitsHeldAt m g f edge)
    (ready : R.PendingHeld m g rest holes f) :
    (R.valuedAt m).FrameAgreesAt n frames g holes [] ∧
    (R.valuedAt m).WaitsHeldAt n g f edge ∧ (R.valuedAt m).PendingHeld n g rest holes f := by
  obtain ⟨fn, r, body, state, point, lookup, atState, ok⟩ := frame
  have carry := edits fn r body state point lookup atState
  obtain ⟨⟨i, j, b', a', point', lookup', atState', away⟩, results, distinct⟩ := ready
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  rw [lookup] at lookup'
  obtain rfl := Option.some.inj lookup'
  rw [atState] at atState'
  obtain rfl := Option.some.inj atState'
  have holders := holderRoots carry
  refine ⟨⟨_, _, _, _, point, lookup, atState, carry.agrees ok⟩, ?_,
    ⟨_, _, _, _, point, lookup, atState, ?_⟩, ?_, distinct⟩
  · exact waitsAt (R := R) (m := m) (n := n) (g := g) (f := f) point target lookup above
      (Realized.ins_of_stateAt lookup atState)
      (fun x named => carry.chain.root (carry.still x (carry.machine x named)))
      (fun z mem valid => carry.chain.root (holders z mem valid))
      (fun e mem write => carry.chain.root (copies e mem write)) waiting
  · intro z mem valid x got
    rw [carry.chain.root (holders z mem valid)] at got
    exact away z mem valid x got
  · intro index q dest
    obtain ⟨upper, decl, u, pt, hb, result, old⟩ := results index q dest
    refine ⟨upper, decl, u, pt, hb, result, ?_⟩
    change pendingPosition R.tc n.store (R.rootTy (g :: rest) n.store) u q = true
    rw [types]
    exact position chain (kept q (List.mem_of_getElem? dest)) old

open Prelude

variable {P : Type}

/-- A close's receiver is private to its activation. The continuation
point alone says nothing about whether the state has arrived. -/
def receiverFit (cells : TypeCells Ty) (content : Ty) (m : Machine P) (st : Strand P) : Bool :=
  match st.pending, st.frames with
  | .endOfLife o (some r) :: _, f :: _ =>
    r == resultPlace f.act && m.store.get? r == some (.owned (.agg false 0 .nil)) &&
    (m.obj? o).any (fun ob => ob.kind == .shared && ob.live && ob.handles == 0) &&
    holdsFitExcept cells m.store content ⟨.state o, []⟩ []
  | _, _ => false

/-- The state moves out of the object and into the private result.
The step leaves no release of the transferred value behind. -/
theorem deliver {m n : Machine P} {sid : StrandId} {o : ObjId} {ob : Obj} {v : Owned}
    {pend : List Pending} (obj : m.obj? o = some ob) (kind : ob.kind = .shared)
    (value : m.store.get? ⟨.state o, []⟩ = some (.owned v))
    (step : endOfLife m sid o (some (resultPlace act)) = .ok (n, pend)) :
    pend = [] ∧ n.store.root? (.state o) = none ∧
      n.store.get? (resultPlace act) = some (Held.owned v).received := by
  simp only [endOfLife, obj, kind, ObjKind.root, Machine.emit_store, Machine.setObj, value,
    resultPlace, Place.binding, Store.put_root] at step
  split at step
  · cases step
  split at step
  · cases step
  cases step
  rw [Machine.emit_store]
  refine ⟨rfl, ?_, ?_⟩
  · rw [Store.root?_setRoot_other _ _ (by simp), Store.root?_setRoot_self]
  · exact Store.root?_setRoot_self _ _ _

/-- Pending work has priority over the continuation. Its private receiver
starts empty and the same frame resumes with the transferred state. -/
theorem pending {cells : TypeCells Ty} {ty : Ty} {m n : Machine P} {st : Strand P}
    {f : Frame P} {fs : List (Frame P)} {o : ObjId} {v : Owned} {effects : List Effect}
    (frames : st.frames = f :: fs) (queue : st.pending = [.endOfLife o (some (resultPlace f.act))])
    (fit : receiverFit cells ty m st = true)
    (value : m.store.get? ⟨.state o, []⟩ = some (.owned v))
    (step : pendingStep m { st with steps := st.steps + 1, pending := [] }
      (.endOfLife o (some (resultPlace f.act))) = .next n effects) :
    m.store.get? (resultPlace f.act) = some (.owned (.agg false 0 .nil)) ∧
    holdsFitExcept cells m.store ty ⟨.state o, []⟩ [] = true ∧
    n.store.root? (.state o) = none ∧ n.store.get? (resultPlace f.act) = some (Held.owned v).received := by
  simp only [receiverFit, frames, queue, Bool.and_eq_true, beq_iff_eq] at fit
  obtain ⟨⟨⟨_, old⟩, object⟩, typed⟩ := fit
  cases obj : m.obj? o with
  | none => simp [obj] at object
  | some ob =>
    simp only [obj, Option.any, Bool.and_eq_true, beq_iff_eq] at object
    simp only [pendingStep] at step
    split at step
    · rename_i next work done
      cases step
      exact ⟨old, typed, (deliver obj object.1.1 value done).2⟩
    · cases step

end Kernel.SuppliedWaiting
