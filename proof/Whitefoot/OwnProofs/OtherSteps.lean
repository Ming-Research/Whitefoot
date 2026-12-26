import Whitefoot.OwnProofs.CallReturn
import Whitefoot.OwnProofs.OpenStateShaped
import Whitefoot.OwnProofs.OtherStrands
import Whitefoot.OwnProofs.RowFormedStep
import Whitefoot.OwnProofs.RowStatements
import Whitefoot.OwnProofs.RowStepsAgree
import Whitefoot.OwnProofs.ShareStep
import Whitefoot.OwnProofs.StackNext
import Whitefoot.OwnProofs.StartStep
import Whitefoot.OwnProofs.StepSharesWaits
import Whitefoot.OwnProofs.WaitingValid

/-!
# Part L4: the steps of a strand that waits (#1811)

`OtherStepsAgree`, for every program (`otherStepsAgree`). A strand that owes
nothing and runs no row waits at a join or at an atomic statement
(`reached_strands`). Its step leaves the running frame at its node or takes it
along the node's edge (`StackNext.along`), so what is left is that the frame
agrees with the state its node leaves in the store and the trace of the step.

* An atomic statement that takes effect changes no store and ends no reference.
  The state its node leaves holds one reference more for each of the statement's
  bindings. Each names an object the strand then holds
  (`StepShares.effect_saved`), it is valid since the begin's row
  (`atomicBindingValid`), and the object's state has the type the binding declares (`OpenStates.atomic_fit`) (`bound_object`).
* A join drops the first activations of the joined strands, which the frames of
  this strand do not read (`ExitOthers.stackAgrees_unread`). A join of one
  binding also puts the strand's result there. The place owns nothing before
  (`result_quiet`), and the analysis judged a write to the whole of it, so the
  result is installed as a creation's handle is (`Creation.Installed.agrees`).
  The step makes the write before it ends the activations. No event of a join
  binds a reference, and then what ends one does not depend on the events' order
  (`valid_reorder`).

With it the statements about the steps of a program that starts strands follow
from the ones proved of every program.
-/

namespace Kernel
namespace OtherSteps

open StepShares

/-! ## Events that bind no reference end the same ones in any order -/

section Order

variable {t : History} {r : Root} {i : Nat} {ts : List Place} {base : RefSupport} {e : Event}

/-- The event puts no reference into a root. -/
def Unbinding (e : Event) : Prop := ∀ r ts b, e.kind ≠ .refBind r ts b

/-- The event does not end a reference of root `r` to the places `ts`. -/
def Spares (r : Root) (ts : List Place) (base : RefSupport) (e : Event) : Prop :=
  ∀ ev, invEvOf (fun _ => none) e = some ev →
    ts.any (invalidates machineRel ev) = false ∧ base.endedBy ev = false ∧
      (match ev with | .scopeEnd rs => rs.contains r | _ => false) = false

theorem last_unbinding (quiet : Unbinding e) : lastBind (t.push e) r = lastBind t r := by
  rw [Creation.last_push]
  split
  · rename_i q us b kind
    exact (quiet q us b kind).elim
  · rfl

theorem last_quiet : ∀ (new : List Event) (t : History), (∀ e ∈ new, Unbinding e) →
    lastBind (t ++ new.toArray) r = lastBind t r
  | [], t, _ => by simp
  | e :: new, t, quiet => by
    rw [ConsumeKeeps.append_cons_toArray, last_quiet new _ fun x hx => quiet x (List.mem_cons_of_mem _ hx),
      last_unbinding (quiet e List.mem_cons_self)]

/-- The last binding of a root is an event of the trace. -/
theorem last_below (last : lastBind t r = some (i, ts, base)) : i < t.size := by
  have all : ∀ z, lastBind t r = some z → z.1 < t.size := by
    unfold lastBind
    refine Joins.fold_inv
      (I := fun acc : Option (Nat × List Place × RefSupport) => ∀ z, acc = some z → z.1 < t.size)
      (fun _ h => by cases h) ?_
    intro acc old k hk z hz
    have lt := List.mem_range.mp hk
    try dsimp only at hz
    split at hz
    · split at hz
      · split at hz
        · cases hz
          exact lt
        · exact old z hz
      · exact old z hz
    · exact old z hz
  exact all _ last

theorem valid_of_push (last : lastBind t r = some (i, ts, base)) (quiet : Unbinding e)
    (valid : refValid (t.push e) r = true) :
    refValid t r = true ∧ Spares r ts base e ∧ completesState r ts base e = false := by
  simp only [refValid, refValidWith, last_unbinding quiet, last, List.all_eq_true, List.mem_filter,
    List.mem_range, Array.size_push] at valid ⊢
  refine ⟨fun k hk => ?_, ?_⟩
  · have old := valid k ⟨Nat.lt_succ_of_lt hk.1, hk.2⟩
    rw [Creation.get_old t e hk.1] at old
    exact old
  · have new := valid t.size ⟨Nat.lt_succ_self _, decide_eq_true (last_below last)⟩
    have there : (t.push e)[t.size]? = some e := by simp
    rw [there] at new
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at new
    obtain ⟨calm, new⟩ := new
    refine ⟨fun ev hev => ?_, calm⟩
    simp only [hev, Bool.and_eq_true, Bool.not_eq_true'] at new
    refine ⟨new.1.1, new.1.2, ?_⟩
    cases ev <;> exact new.2

theorem valid_quiet : ∀ (new : List Event) (t : History), lastBind t r = some (i, ts, base) →
    (∀ e ∈ new, Unbinding e) →
      (refValid (t ++ new.toArray) r = true ↔
        refValid t r = true ∧ ∀ e ∈ new, Spares r ts base e ∧ completesState r ts base e = false)
  | [], t, _, _ => by simp
  | e :: new, t, last, quiet => by
    have here := quiet e List.mem_cons_self
    have same : lastBind (t.push e) r = lastBind t r := last_unbinding here
    rw [ConsumeKeeps.append_cons_toArray,
      valid_quiet new (t.push e) (same.trans last) fun x hx => quiet x (List.mem_cons_of_mem _ hx)]
    constructor
    · rintro ⟨valid, rest⟩
      obtain ⟨old, spares⟩ := valid_of_push last here valid
      refine ⟨old, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact spares
      · exact rest x hx
    · rintro ⟨valid, all⟩
      obtain ⟨spares, calm⟩ := all e List.mem_cons_self
      exact ⟨Creation.valid_push last valid e same spares calm,
        fun x hx => all x (List.mem_cons_of_mem _ hx)⟩

/-- A reference valid after events that bind none is valid after some of them
in any order. -/
theorem valid_reorder {A B : List Event} (sub : ∀ e ∈ B, e ∈ A) (quiet : ∀ e ∈ A, Unbinding e)
    (valid : refValid (t ++ A.toArray) r = true) : refValid (t ++ B.toArray) r = true := by
  obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
  rw [last_quiet A t quiet] at last
  obtain ⟨old, all⟩ := (valid_quiet A t last quiet).mp valid
  exact (valid_quiet B t last fun e he => quiet e (sub e he)).mpr ⟨old, fun e he => all e (sub e he)⟩

theorem unbinding_of_inert (h : ConsumeKeeps.InertKind e.kind) : Unbinding e := by
  intro r ts b kind
  rw [kind] at h
  exact h

theorem apart_of_inert {Z : Root → Prop} (h : ConsumeKeeps.InertKind e.kind) : StrandLocal.EvApart Z e := by
  refine ⟨fun q ts b kind => ?_, fun a kind => ?_, fun rs kind => ?_, fun o kind => ?_⟩
  all_goals
    rw [kind] at h
    exact False.elim h

/-- An emission appends events of its kinds, or nothing where the machine
keeps no trace. -/
theorem emit_appends {P : Type} (m : Machine P) (s : StrandId) (ks : List EvKind) :
    ∃ new : List Event, (m.emit s ks).trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, e.kind ∈ ks := by
  cases record : m.record with
  | true => exact ExitSeparate.emit_new m s ks record
  | false =>
    refine ⟨[], ?_, fun _ h => by cases h⟩
    unfold Machine.emit
    simp [record]

end Order

/-! ## The state a waiting node leaves -/

section States

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {store : Store} {trace trace' : History}
  {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {a out : AState Ty} {name : String} {t : Ty}

/-- A frame that agrees before an atomic statement takes effect agrees with the
state the statement's node leaves, whose binding holds a valid reference to the
whole state of an object of the type it declares. -/
theorem bound_object {o : ObjId} (old : frameAgrees tc val store trace rt b act [] [] a = true)
    (carried : ∀ r, refValid trace r = true → refValid trace' r = true) (roots : RootsExist store)
    (saved : store.root? (.binding act name) = some (.ref ⟨.state o, []⟩))
    (valid : refValid trace (.binding act name) = true) (decl : b.decl? name = some (t, .ref))
    (stateTy : rt (.state o) = some t) (fit : holdsFitExcept tc store t ⟨.state o, []⟩ [] = true) :
    frameAgrees tc val store trace' rt b act [] [] (a.bindRef name [.path ⟨.state name, []⟩]) = true := by
  have present : store.placeExists ⟨.state o, []⟩ = true := by
    have held := fit
    unfold holdsFitExcept at held
    cases root : store.get? ⟨.state o, []⟩ with
    | none => simp [root, exemptUnder] at held
    | some x =>
      cases x with
      | owned v => exact RowFormedStep.value_exists roots root
      | ref => simp [root, exemptUnder] at held
      | range => simp [root, exemptUnder] at held
  have old := ConsumeKeeps.frameAgrees_valid (fun _ hq => hq) carried old
  have valid := carried _ valid
  unfold frameAgrees at old ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, refsTyped] at old ⊢
  obtain ⟨⟨⟨fits, owners⟩, ⟨⟨apart, entries, typed⟩, formed⟩⟩, holders⟩ := old
  refine ⟨⟨⟨fits, owners⟩, ⟨⟨apart, entries, fun h hm => ?_⟩, formed⟩⟩, fun h hm => ?_⟩
  · simp only [AState.bindRef, List.mem_append, List.mem_filter, List.mem_singleton] at hm
    rcases hm with ⟨hm, _⟩ | rfl
    · exact typed h hm
    · simp [holderTyped, decl, bindingTyped, saved, typedAt, stateTy, typeUnder, Place.covers]
  · simp only [AState.bindRef, List.mem_append, List.mem_filter, List.mem_singleton] at hm
    rcases hm with ⟨hm, _⟩ | rfl
    · exact holders h hm
    · simp [saved, valid, present, fit, decl, heldFits, selFitsExcept, selectorRootsLive, Held.selectors, Held.sel?,
        Held.targets, locHolds, locSelects, concretize, rootSel, Sel.matchesCapture, Held.base, Loc.boundedAt,
        boundedIn, shapedAlong, Loc.known]

omit [DecidableEq Ty] in
private theorem selFits_more {holes : List Place} {sel : Option Sel} (h : selFitsExcept tc store [] t sel = true) :
    selFitsExcept tc store holes t sel = true := by
  cases sel with
  | none => simp [selFitsExcept] at h
  | some sel =>
    obtain ⟨v, eq, each⟩ := RowFormedStep.selFits_iff.mp h
    exact RowFormedStep.selFits_iff.mpr ⟨v, eq, fun q hq => holdsFit_mono (fun _ no => by cases no) (each q hq)⟩

/-- The binding a joined strand's result lands in holds nothing whose release
does work: the analysis holds it dead, or its type is primitive. -/
theorem result_quiet (law : LawfulCells tc) (old : frameAgrees tc val store trace rt b act [] [] a = true)
    (decl : b.decl? name = some (t, .own)) (lands : name ∈ a.live → tc.primitive t = true) {held : Held}
    (root : store.root? (.binding act name) = some held) : held.releaseWork = false := by
  unfold frameAgrees fitsIn liveFit ownersLive at old
  simp only [Bool.and_eq_true, List.all_eq_true] at old
  obtain ⟨⟨⟨⟨⟨live, _⟩, _⟩, ⟨owners, _⟩⟩, _⟩, _⟩ := old
  by_cases here : name ∈ a.live
  · have fit := live name here
    simp only [decl] at fit
    unfold holdsFitExcept at fit
    have read : store.get? (Place.binding act name) = some held := root
    cases held with
    | owned v =>
      refine RowOwners.primitive_quiet law (lands here) (v := v) ?_
      simpa [read, exemptUnder, fitsTyExcept, fitsTy] using fit
    | ref => simp [read, exemptUnder] at fit
    | range => simp [read, exemptUnder] at fit
  · have mem : Root.binding act name ∈ store.activationRoots act :=
      (StrandLocal.SameOn.mem_activationRoots store act _).mpr ⟨name, rfl, by rw [root]; rfl⟩
    have owned := owners _ mem
    simpa [root, decl, here] using owned

/-- A frame that agrees with the state on entry to a join agrees with the
state after it but at the binding the result lands in. -/
theorem opened (old : frameAgrees tc val store trace rt b act [] [] a = true)
    (quiet : ∀ held, store.root? (.binding act name) = some held → held.releaseWork = false)
    (keep : ∀ y ∈ a.live, y ∈ out.live) (more : ∀ y ∈ out.live, y ∈ a.live ∨ y = name)
    (kept : ∀ z ∈ out.holders, z.invalid = none → z ∈ a.holders) :
    frameAgrees tc val store trace rt b act [Place.binding act name] [] out = true := by
  have fewer : ∀ d ∈ ([] : List Place), d ∈ [Place.binding act name] := fun _ no => by cases no
  unfold frameAgrees fitsIn ownersLive at old ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, refsTyped] at old ⊢
  obtain ⟨⟨⟨⟨⟨live, entry⟩, temps⟩, ⟨owners, _⟩⟩, ⟨⟨apart, entries, typed⟩, formed⟩⟩, holders⟩ := old
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨apart, entries, fun z hz => ?_⟩, formed⟩⟩, fun z hz => ?_⟩
  · unfold liveFit at live ⊢
    refine List.all_eq_true.mpr fun y hy => ?_
    cases declared : b.decl? y with
    | none => rfl
    | some pair =>
      obtain ⟨u, mode⟩ := pair
      cases mode with
      | ref => rfl
      | own =>
        rcases more y hy with before | rfl
        · have fit := List.all_eq_true.mp live y before
          simp only [declared] at fit
          exact holdsFit_mono fewer fit
        · refine holdsFit_of_exempt ?_
          simp [exemptUnder, Place.covers, Place.binding]
  · unfold entryTargetsFit at entry ⊢
    refine List.all_eq_true.mpr fun ⟨y, u, mode⟩ hp => ?_
    have fit := List.all_eq_true.mp entry _ hp
    simp only [Bool.or_eq_true] at fit ⊢
    exact fit.imp_right selFits_more
  · unfold temporariesFit at temps ⊢
    dsimp only at temps ⊢
    refine List.all_eq_true.mpr fun r hr => ?_
    have fit := List.all_eq_true.mp temps r hr
    cases r with
    | binding c y =>
      simp only [Bool.or_eq_true] at fit ⊢
      refine fit.imp_right fun fit => ?_
      cases index : (List.range b.params.length).find? (tempName "arg" · == y) with
      | none =>
        cases root : store.root? (.binding c y) with
        | none => rfl
        | some held => simp [index, root] at fit
      | some i =>
        cases root : store.root? (.binding c y) with
        | none => rfl
        | some held =>
          cases param : b.params[i]? with
          | none => cases held <;> simp [index, root, param] at fit
          | some p =>
            obtain ⟨z, u, mode⟩ := p
            cases held <;> cases mode <;> simp only [index, root, param, Bool.and_eq_true] at fit ⊢
            all_goals first
              | exact holdsFit_mono fewer fit
              | exact ⟨selFits_more fit.1, fit.2⟩
              | cases fit
    | _ => rfl
  · intro r hr
    have owned := owners r hr
    cases r with
    | binding c y =>
      cases root : store.root? (.binding c y) with
      | none => rfl
      | some held =>
        simp only [root, Bool.or_eq_true] at owned ⊢
        rcases owned with ((free | lives) | temp) | owed
        · exact .inl (.inl (.inl free))
        · refine .inl (.inl (.inr ?_))
          revert lives
          cases b.decl? y with
          | none => exact id
          | some pair =>
            obtain ⟨u, mode⟩ := pair
            cases mode with
            | own => exact fun lives => List.contains_iff_mem.mpr (keep y (List.contains_iff_mem.mp lives))
            | ref => exact id
        · exact .inl (.inr temp)
        · exact .inr owed
    | _ => rfl
  · intro q hq
    rw [List.mem_singleton.mp hq]
    show (act != act || match store.root? (.binding act name) with
      | some h => !h.releaseWork
      | none => true) = true
    cases root : store.root? (.binding act name) with
    | none => simp
    | some held => simp [quiet held root]
  · cases valid : z.invalid with
    | some _ => rfl
    | none =>
      have fit := typed z (kept z hz valid)
      rw [valid] at fit
      exact fit
  · cases valid : z.invalid with
    | some _ => rfl
    | none =>
      have fit := holders z (kept z hz valid)
      simp only [valid, Option.isSome_none, Bool.false_or] at fit ⊢
      cases root : store.root? (.binding act z.name) with
      | none => simp [root] at fit
      | some held =>
        cases targets : held.targets with
        | none => simp [root, targets] at fit
        | some ts =>
          simp only [root, targets, Bool.and_eq_true] at fit ⊢
          exact ⟨fit.1, RowFormedStep.heldFits_mono (K := []) (L := [Place.binding act name]) fewer fit.2⟩

end States

/-! ## A step that replaces its own strand -/

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {g : Frame P} {rest : List (Frame P)}

omit [Code C P] in
/-- The strand's stack agrees whatever more its strand owes. -/
private theorem stack_more {frames : List (Frame P)} {releasing : List Place} (h : R.StackAgrees m [] [] frames) :
    R.StackAgrees m [] releasing frames := by
  cases frames with
  | nil => exact True.intro
  | cons f rest =>
    obtain ⟨⟨fn, j, b, a, point, body, state, agree⟩, waits⟩ := h
    exact ⟨⟨fn, j, b, a, point, body, state,
      ConsumeKeeps.frameAgrees_valid (fun _ no => by cases no) (fun _ valid => valid) agree⟩, waits⟩

private theorem allAgree_replaced (hfrom : R.StepFrom m s st m') {X : Strand P}
    (strands : m'.strands = Strands.setL m.strands X) (id : X.id = s)
    (quiet : X.awaited = []) (stack : m'.ended = none → R.StackAgrees m' [] [] X.frames) : R.AllAgree m' := by
  refine RowControl.allAgree_of_others otherStrandsAgree hfrom (SharesKept.own_strand hfrom strands id)
    (fun going => by rw [quiet]; exact stack_more (stack going)) fun _ t x old new => ?_
  rcases SharesKept.strand_after strands id new with ⟨same, _⟩ | ⟨_, before⟩
  · rw [same, hfrom.2.2.1] at old
    cases old
  · rw [before] at old
    cases old

/-- The stack of a strand that owes nothing, each frame under the valuation it
has at the machine. -/
private theorem stack_before (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (idle : st.awaited = []) (hfr : st.frames = g :: rest)
    (live : m.ended = none) : (R.valuedAt m).StackAgrees m [] [] st.frames := by
  have stack := hfrom.2.1.2 live s st hfrom.2.2.1
  rw [idle, hp, hfr] at stack
  rw [hfr]
  obtain ⟨top, waits⟩ := stack
  exact ⟨top, (Realized.suspendedAgree_valuedAt (m := m) (x := m) (y := m) rfl rfl [] g rest fun _ _ => rfl).mpr
    waits⟩

/-! ## An atomic statement that waits or takes effect -/

/-- A step of a guard reads. -/
private theorem atomic_quiet (reach : R.Reached m) {n : Machine P} {e : List Effect} {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : P} (live : m.ended = none) (hs : m.strand? s = some st)
    (running : st.completed = false) (unspent : m.exhausted R.env = false) (hp : st.pending = [])
    (hm : st.mode = .atomic o hd seen next) (step : stepStrand R.code R.env m s = .next n e) (Z : Root → Prop) :
    OtherStrands.Quiet Z m n := by
  simp only [stepStrand, live, hs, running, unspent, hp, hm, Bool.false_eq_true, ↓reduceIte] at step
  exact (OtherStrands.Quiet.refl (ExitHistory.recording reach)).guarded step

/-- A step of a strand whose atomic statement has begun and not taken effect
keeps the invariant; the strand waits at the statement still, or leaves its node. -/
theorem atomic_agrees (hfrom : R.StepFrom m s st m') (hp : st.pending = []) {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : P} (hfr : st.frames = g :: rest) (hm : st.mode = .atomic o hd seen next)
    (free : st.holding = []) (waits : Strands.AtomicWait R.prog R.nodeOf g next) :
    R.AllAgree m' ∧ (m'.ended = none → R.LeftOrWaits m' s g) := by
  have reached := hfrom.next_reached
  have reach := hfrom.1
  have hs := hfrom.2.2.1
  have run := hfrom.2.2.2.2.2.1
  have taken := hfrom.2.2.2.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have sid : st.id = s := ExitOthers.strand_id hs
  obtain ⟨n, e, hss, rfl⟩ := ConsumeKeeps.stepBy_commit hfrom.2.2.2.1
  obtain ⟨live, ⟨st0, hs0, running⟩, unspent⟩ := stepStrand_next_shape hss
  obtain rfl := Option.some.inj (hs.symm.trans hs0)
  have quiet := atomic_quiet reach live hs running unspent hp hm hss
  have stored : (commit n e).store = m.store := StackOrder.atomic_store (u := n) live hs running unspent hp hm hss
  obtain ⟨X, strands, xid, _, _, _, _, _, kind⟩ :=
    Strands.atomic_strands live hs running unspent hp hm hfr hss
  have strands : (commit n e).strands = Strands.setL m.strands X := strands
  have own := SharesKept.own_strand hfrom strands (xid.trans sid)
  have before := hfrom.2.1.2 live s st hs
  have idle : st.awaited = [] := by simp [Strand.awaited, hm]
  rw [idle, hp] at before
  have still : X.awaited = [] := by
    rcases kind with ⟨_, _, _, mode⟩ | ⟨_, mode, _⟩ <;> simp [Strand.awaited, mode]
  rcases kind with ⟨_, stack, _, stays⟩ | ⟨holding, runs, stack⟩
  · have waiting : X.mode ≠ .run := by
      rw [stays]
      exact nofun
    have away : ¬ X.atHost := by
      rintro ⟨_, _, _, _, _, mode⟩
      cases stays.symm.trans mode
    refine ⟨allAgree_replaced hfrom strands (xid.trans sid) still fun _ => ?_,
      fun _ => ⟨X, g, rest, own, stack.trans hfr, rfl, .inr ⟨waiting, away, rfl⟩⟩⟩
    obtain ⟨new, grows, apart⟩ := (quiet (StrandLocal.Readable s st.holding)).events
    have ranges : rangesWellFormed m.store = true := by
      rw [hfr] at before
      obtain ⟨⟨_, _, _, _, _, _, _, agrees⟩, _⟩ := before
      exact ExitOthers.rangesWellFormed_of_frameAgrees agrees
    rw [stack]
    refine ExitOthers.stackAgrees_of_unread stateRootsHeld reach live taken hs own stack ?_ ranges (by rw [stored])
      ⟨new, [], ?_, fun e he => (apart e he).1, fun _ h => by cases h⟩ before
    · rw [stored]
      exact ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
    · show n.trace = _
      rw [grows]
      simp
  · suffices both : (commit n e).ended = none →
        R.StackAgrees (commit n e) [] [] X.frames ∧ R.LeftWith (commit n e) g from
      ⟨allAgree_replaced hfrom strands (xid.trans sid) still fun ended => (both ended).1,
        fun ended => ⟨X, _, _, own, stack, rfl, .inl ⟨runs, (both ended).2⟩⟩⟩
    intro ended
    obtain ⟨new, grows, apart⟩ := (quiet fun _ => True).events
    have carried : ∀ r, refValid m.trace r = true → refValid (commit n e).trace r = true := by
      intro r valid
      obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
      show refValid n.trace r = true
      rw [grows]
      exact (StrandLocal.valid_extend (Z := fun _ => True) (fun _ _ => True.intro) (fun _ _ => True.intro) True.intro
        new last valid fun e he => (apart e he).1).2
    have shaped := OpenStates.atomic_fit reach run run.fits live hs running unspent hp hm hfr free
      waits hss
    have before := stack_before hfrom hp (by simp [Strand.awaited, hm]) hfr live
    rw [hfr] at before
    obtain ⟨⟨fn, j, b, a, point, body, state, agree⟩, below⟩ := before
    have point : R.nodeOf g.point = some (fn, j) := point
    have agree : frameAgrees R.tc (R.val m g) m.store m.trace (R.rootTy st.frames m.store) b g.act [] [] a = true := by
      rw [hfr]
      exact agree
    obtain ⟨fn', j', b', node, point', body', atNode, ⟨k, nextAt, edge⟩, x, p, guard, last⟩ := waits
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
    obtain rfl := Option.some.inj (body.symm.trans body')
    have edge : k ∈ node.succ ∨ node.back = some k := by simpa using edge
    obtain ⟨left, formed⟩ := out_of reach body atNode state
    have only := single_of formed last rfl
    have inNode : Ev.atomicBegin x p guard ∈ node.evs := Ev.mem_of_getLast? last
    have atNode' := List.mem_of_getElem? atNode
    have binder : ∀ y ∈ (Ev.atomicBegin x p guard).begun, y ∈ b.atomicBinders :=
      fun y hy => Body.mem_atomicBinders.mpr ⟨node, atNode', _, inNode, hy⟩
    have atomic := StateLanding.atomic_of_binder (binder x (Ev.target_begun x p guard))
    have names := effect_saved reach live hs hfr reached ended own stack stored point body atNode nextAt edge atomic only
    have label := (((Hold.hold_inv reach).wl st mem).2 o hd seen next g rest hm hfr fn j k b x point nextAt body atomic
      ⟨fn, j, b, node, point, body, atNode, p, guard, last⟩).2
    -- each binding of the statement names an object the strand then holds, whose state has the binding's type
    have named : ∀ y ∈ (Ev.atomicBegin x p guard).begun, ∃ i t, m.store.root? (.binding g.act y) = some (.ref ⟨.state i, []⟩) ∧
        b.decl? y = some (t, .ref) ∧ R.rootTy st.frames m.store (.state i) = some t ∧
        holdsFitExcept R.tc m.store t ⟨.state i, []⟩ [] = true := by
      intro y hy
      have nd := Body.binders_nodup (Guards.atomicsFormed_of_form reach.1.2.1 body)
      obtain ⟨i, held, saved⟩ := names.each y ((Body.statementBinders_begun nd atNode' inNode).mpr hy)
      obtain ⟨t, decl, stateTy⟩ := binder_type reach mem hfr point body (binder y hy) saved
      obtain ⟨t', ⟨w, hw, k', hk, fn', j', b', z, point', body', hz, root', decl'⟩, fits⟩ :=
        (shaped X (List.mem_of_find?_eq_some own)).1 [] { g with point := next } rest (by rw [stack]; rfl)
          ⟨b, x, fn, k, nextAt, body, atomic, label⟩ i held
      have alike := (StatementBindings.bindersTyped_reached reach).agree i _ _
        ⟨k', b', z, ⟨w, hw, hk, fn', j', point', body', hz⟩, ⟨[], root'⟩, decl'⟩
        ⟨g, b, y, ⟨st, mem, by rw [hfr]; exact List.mem_cons_self, fn, j, point, body, binder y hy⟩, ⟨[], saved⟩, decl⟩
      obtain rfl : t' = t := (Prod.mk.inj (Option.some.inj alike)).1
      have same : n.store = m.store := stored
      rw [same, still] at fits
      exact ⟨i, t', saved, decl, stateTy, fits⟩
    have output : (passEvents (ctxAt R.tc (R.pr fn) b j) a node.evs).1 = a.bindStates (guard.named x p) := by
      rw [only]
      rfl
    rw [output] at left
    have top : frameAgrees R.tc (R.val m g) (commit n e).store (commit n e).trace
        (R.rootTy st.frames (commit n e).store) b g.act [] [] (a.bindStates (guard.named x p)) = true := by
      rw [stored]
      refine AState.bindStates_keeps (I := fun s => frameAgrees _ _ _ _ _ b g.act [] [] s = true)
        (ConsumeKeeps.frameAgrees_valid (fun _ hq => hq) carried agree) fun s agrees y hy => ?_
      have begun : y.1 ∈ (Ev.atomicBegin x p guard).begun := List.mem_map.mpr ⟨y, hy, rfl⟩
      obtain ⟨i, t, saved, decl, stateTy, fit⟩ := named y.1 begun
      exact bound_object agrees (fun _ valid => valid) (PlaceFrame.reached reach.2.2.1).2.1 saved
        (carried _ (atomicBindingValid reach run mem hm hfr
          ⟨fn, j, b, node, point, body, atNode, _, last, begun⟩)) decl stateTy fit
    refine ⟨?_, fn, j, b, _, _, _, _, point, body, left, top⟩
    refine StackNext.along hfrom hfr (cs := g.children) own stack point body atNode nextAt edge left top ?_
    · rw [hfr]
      exact ConsumeKeeps.suspendedAgree_valid stored carried rest [] g below

/-! ## A join that goes on -/

private theorem dropped_single : ∀ (acts : List ActId) (u : Store), (u.roots.map (·.1)).Nodup →
    ((dropped acts u).roots.map (·.1)).Nodup
  | [], _, single => single
  | a :: acts, u, single => dropped_single acts (u.dropActivation a)
      (List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) single)

private theorem dropped_root : ∀ (acts : List ActId) (u : Store) {r : Root} {x : Held},
    (dropped acts u).root? r = some x → u.root? r = some x
  | [], _, _, _, found => found
  | a :: acts, u, _, _, found => Store.root?_of_dropActivation (dropped_root acts (u.dropActivation a) found)

private theorem dropped_acts : ∀ (acts : List ActId) (u : Store) {a : ActId}, a ∉ acts →
    (a ∈ (dropped acts u).acts ↔ a ∈ u.acts)
  | [], _, _, _ => Iff.rfl
  | act :: acts, u, a, no => by
    have ne : a ≠ act := fun eq => no (by rw [eq]; exact List.mem_cons_self)
    refine (dropped_acts acts (u.dropActivation act) fun mem => no (List.mem_cons_of_mem _ mem)).trans ?_
    simp [Store.dropActivation, ne]

/-- A step of a strand that joins keeps the invariant and leaves its node. -/
theorem joining_agrees (hfrom : R.StepFrom m s st m') (hp : st.pending = []) {ids : List StrandId}
    {next : P} (hfr : st.frames = g :: rest) (hm : st.mode = .joining ids [] next)
    (joins : Strands.Joining R.tc R.prog R.nodeOf m.strands g ids next) :
    R.AllAgree m' ∧ R.LeftOrWaits m' s g := by
  have reach := hfrom.1
  have hs := hfrom.2.2.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have sid : st.id = s := ExitOthers.strand_id hs
  obtain ⟨n, e, hss, rfl⟩ := ConsumeKeeps.stepBy_commit hfrom.2.2.2.1
  obtain ⟨live, ⟨st0, hs0, running⟩, unspent⟩ := stepStrand_next_shape hss
  obtain rfl := Option.some.inj (hs.symm.trans hs0)
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  have done := Hold.joining_done live hs running unspent hp hm hss
  obtain ⟨X, strands, xid, _, _, _, _, _, _, runs, stack⟩ :=
    Strands.joining_strands live hs running unspent hp hm hfr hss
  obtain ⟨w, results, stored, emitted⟩ := joining_writes live hs running unspent hp hm hss
  have strands : (commit n e).strands = Strands.setL m.strands X := strands
  have own := SharesKept.own_strand hfrom strands (xid.trans sid)
  obtain ⟨fn, j, b, node, point, body, atNode, ⟨k, nextAt, edge⟩, kind, childs⟩ := joins
  have edge : k ∈ node.succ ∨ node.back = some k := by simpa using edge
  have top : g ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have mine : g.act.1 = s := (ExitHistory.frame_ids reach live mem g top).trans sid
  have notMine : s ∉ ids := joined_frameless reach done hs (by rw [hfr]; exact List.cons_ne_nil _ _)
  -- the events of the step: the joins, the results' writes, and the ends of the activations
  obtain ⟨J, joined, joinKinds⟩ := emit_appends m s (ids.map EvKind.join)
  obtain ⟨E, ending, endKinds⟩ := emit_appends w s ((ids.map fun i => (i, 0)).flatMap (activationEnd w))
  have traced : (commit n e).trace = w.trace ++ E.toArray := emitted.trans ending
  have inert : ∀ x ∈ J, ConsumeKeeps.InertKind x.kind := by
    intro x hx
    obtain ⟨i, _, eq⟩ := List.mem_map.mp (joinKinds x hx)
    rw [← eq]
    exact True.intro
  have ends : ∀ x ∈ E, ∃ i ∈ ids, ∃ roots, x.kind = .scopeEnd roots ∧ ∀ r ∈ roots, ∃ y, r = .binding (i, 0) y := by
    intro x hx
    obtain ⟨act, ha, kind⟩ := List.mem_flatMap.mp (endKinds x hx)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact ⟨i, hi, OwedRetire.activationEnd_own kind⟩
  have endsApart : ∀ x ∈ E, StrandLocal.EvApart (StrandLocal.Readable s st.holding) x := by
    intro x hx
    obtain ⟨i, hi, roots, kind, all⟩ := ends x hx
    refine ExitOthers.evApart_scopeEnd kind fun r hr => ?_
    obtain ⟨y, rfl⟩ := all r hr
    exact OwedRetire.own_unread (s := i) rfl fun same => notMine (same ▸ hi)
  have quietJ : ∀ x ∈ J, Unbinding x := fun x hx => unbinding_of_inert (inert x hx)
  have quietE : ∀ x ∈ E, Unbinding x := by
    intro x hx r ts base bind
    obtain ⟨_, _, _, kind, _⟩ := ends x hx
    rw [kind] at bind
    cases bind
  -- the machine without the joined strands' activations, and without their results
  let x : Machine P := { m with
    store := dropped (ids.map fun i => (i, 0)) m.store
    trace := (m.trace ++ J.toArray) ++ E.toArray }
  have before := stack_before hfrom hp (by simp [Strand.awaited, hm]) hfr live
  have ranges : rangesWellFormed m.store = true := by
    rw [hfr] at before
    obtain ⟨⟨_, _, _, _, _, _, _, agrees⟩, _⟩ := before
    exact ExitOthers.rangesWellFormed_of_frameAgrees agrees
  have ranges' : rangesWellFormed x.store = true := dropped_ranges ranges
  have same : StrandLocal.SameOn (StrandLocal.Readable s st.holding) m.store x.store := by
    refine ⟨fun r reads => dropped_reads m.store notMine reads, fun a y (reads : a.1 = s) => ?_⟩
    refine dropped_acts _ _ fun ended => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ended
    have eq : i = s := reads
    exact notMine (eq ▸ hi)
  have after : (R.valuedAt m).StackAgrees x [] [] st.frames :=
    ExitOthers.stackAgrees_unread (v := fun _ g => R.val m g) stateRootsHeld reach live hs
      (dropped_single _ _ (reachableWellFormed C P R.code R.env m reach.2.2.1).2.1) same ranges
      (ranges'.trans ranges.symm)
      ⟨J, E, rfl, fun e he => apart_of_inert (inert e he), endsApart⟩ (fun _ _ _ _ _ _ _ _ _ => .inl rfl) before
  rw [hfr] at after
  obtain ⟨⟨fn', j', b', a, point', body', state, agree⟩, below⟩ := after
  have point' : R.nodeOf g.point = some (fn', j') := point'
  have body' : R.prog[fn']? = some b' := body'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
  obtain rfl := Option.some.inj (body.symm.trans body')
  have state : R.stateAt fn j = some a := state
  have agree : frameAgrees R.tc (R.val m g) x.store x.trace (R.rootTy st.frames x.store) b g.act [] [] a = true := by
    rw [hfr]
    exact agree
  have below : (R.valuedAt m).SuspendedAgree x st.frames [] g rest := by
    rw [hfr]
    exact below
  obtain ⟨left, formed⟩ := out_of reach body atNode state
  rcases kind with ⟨last, noResult⟩ | ⟨name, i, y, last, rfl, hy, to⟩
  · -- a join of every strand writes nothing
    have untouched := joinResults_none ids results (fun i hi => by rw [Machine.emit_strands]; exact noResult i hi)
    have only := single_of formed last rfl
    have output : (passEvents (ctxAt R.tc (R.pr fn) b j) a node.evs).1 = a := by rw [only]; rfl
    rw [output] at left
    have still : w.store = m.store := by rw [untouched, Machine.emit_store]
    have stored : (commit n e).store = x.store := stored.trans (congrArg (dropped _) still)
    have traced : (commit n e).trace = (m.trace ++ J.toArray) ++ E.toArray := by rw [traced, untouched, joined]
    have top : frameAgrees R.tc (R.val m g) (commit n e).store (commit n e).trace
        (R.rootTy st.frames (commit n e).store) b g.act [] [] a = true := by
      rw [stored, traced]
      exact agree
    refine ⟨allAgree_replaced hfrom strands (xid.trans sid) (Strand.awaited_run runs) fun _ => ?_,
      X, _, _, own, stack, rfl, .inl ⟨runs, fn, j, b, a, _, _, _, point, body, left, top⟩⟩
    refine StackNext.along hfrom hfr (cs := g.children) own stack point body atNode nextAt edge left top ?_
    · exact ConsumeKeeps.suspendedAgree_valid stored (fun r valid => by rw [traced]; exact valid) rest [] g below
  · -- a join of one binding puts the strand's result there
    have only := single_of formed last rfl
    have found : (m.emit s ([i].map EvKind.join)).strand? i = some y := by
      unfold Machine.strand?
      rw [Machine.emit_strands]
      exact hy
    obtain ⟨v, result⟩ := joinResults_result results found to
    obtain ⟨y', hy', child⟩ := childs i (List.mem_singleton_self i)
    obtain rfl := Option.some.inj (hy.symm.trans hy')
    obtain ⟨fn', k', b', T, point', body', decl, _, fits⟩ := child name to
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
    obtain rfl := Option.some.inj (body.symm.trans body')
    obtain ⟨v, rfl, fit⟩ := fits v result
    obtain ⟨put, wrote⟩ := joinResults_one results found to result (Strand.reached_nil shape.redirect _)
    have recOn : (m.emit s ([i].map EvKind.join)).record = true :=
      (Machine.emit_record _ _ _).trans (ExitHistory.recording reach)
    let W : Event := ⟨s, Creation.written (Place.binding g.act name), (m.emit s ([i].map EvKind.join)).originOf s, false⟩
    have wrote : w.trace = (m.trace ++ J.toArray).push W := by
      rw [← joined]
      exact resultTrace (m' := w) (s := s) (d := Place.binding g.act name) recOn wrote
    have quietW : Unbinding W := fun _ _ _ kind => absurd kind (by simp [W, Creation.written])
    have fresh : g.act ∉ ([i].map fun i => ((i, 0) : ActId)) := by
      intro hi
      obtain ⟨z, hz, eq⟩ := List.mem_map.mp hi
      have same : z = s := (congrArg Prod.fst eq).trans mine
      exact notMine (same ▸ hz)
    have set : (commit n e).store = x.store.setRoot (.binding g.act name) (some (.owned v)) := by
      rw [Machine.emit_store, Place.binding, Store.put_root] at put
      refine stored.trans ?_
      rw [← Option.some.inj put]
      exact dropped_set _ _ _ fresh
    have put : x.store.put (Place.binding g.act name) (some (.owned v)) = some (commit n e).store := by
      rw [Place.binding, Store.put_root, set]
    -- the step ends the activations after its write
    let y : Machine P := { x with store := (commit n e).store, trace := x.trace.push W }
    have reorder : ∀ r, refValid y.trace r = true → refValid (commit n e).trace r = true := by
      intro r valid
      have first : y.trace = m.trace ++ (J ++ E ++ [W]).toArray := by
        apply Array.ext'
        simp [y, x]
      have second : (commit n e).trace = m.trace ++ (J ++ W :: E).toArray := by
        rw [traced, wrote]
        apply Array.ext'
        simp
      rw [first] at valid
      rw [second]
      refine valid_reorder (fun e he => ?_) (fun e he => ?_) valid
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with he | he | he
        · exact .inl (.inl he)
        · exact .inr he
        · exact .inl (.inr he)
      · rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · exact quietJ e he
          · exact quietE e he
        · rw [List.mem_singleton.mp he]
          exact quietW
    -- the place owns nothing before the write
    have output : (passEvents (ctxAt R.tc (R.pr fn) b j) a node.evs).1 =
        (writeEffect (ctxAt R.tc (R.pr fn) b j) a (wholeOf name)).bind name := by
      rw [only]
      rfl
    rw [output] at left
    have law : LawfulCells R.tc := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := reach.1
      exact law
    have lands : name ∈ a.live → R.tc.primitive T = true := by
      intro alive
      have form := reach.1.2.1
      simp only [programFormed, Bool.and_eq_true] at form
      obtain ⟨T', mode, declared, primitive⟩ := RowOwners.land_live (pre := []) form.1.2 body atNode
        (Realized.ins_of_stateAt body state) only (.inr (.inr (.inr (.inl rfl)))) alive
      rw [decl] at declared
      cases declared
      exact primitive
    have keptIn : ∀ z ∈ (writeEffect (ctxAt R.tc (R.pr fn) b j) a (wholeOf name)).holders, z.invalid = none →
        z ∈ a.holders := fun z hz valid => (RowEditAccess.write_survives _ _ _ z valid hz).1
    have before : frameAgrees R.tc (R.val m g) x.store x.trace (R.rootTy st.frames x.store) b g.act
        [Place.binding g.act name] [] ((writeEffect (ctxAt R.tc (R.pr fn) b j) a (wholeOf name)).bind name) = true := by
      refine opened agree (fun held root => result_quiet law agree decl lands root) (fun z hz => ?_) (fun z hz => ?_)
        keptIn
      · exact RowOwners.mem_bind _ (by rw [RowOwners.live_write]; exact hz)
      · have more := RowOwners.sub_bind hz
        rw [RowOwners.live_write] at more
        exact more
    -- the result is installed at the place
    obtain ⟨receives, good⟩ := Creation.receiver_at reach hfr point body atNode left decl ⟨a, rfl⟩ x.store
    have outside : passedRefsOutside x.store g.act = true := dropped_outside (StackOrder.passedOutsideAt reach g.act)
    have clear : ∀ z ∈ ((writeEffect (ctxAt R.tc (R.pr fn) b j) a (wholeOf name)).bind name).holders,
        z.invalid = none → ∀ held, x.store.root? (.binding g.act z.name) = some held →
          held.selectsInside (Place.binding g.act name) = false := by
      intro z hz valid held root
      have shares := same_keeps reach live hfrom.2.1 hfrom.2.2.2.2.1 hs (u := x.store)
        (fun r reads => dropped_reads m.store notMine reads) g top
      obtain ⟨⟨fn', j', b', a', G, point', body', state', shared⟩, _⟩ := shares
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
      obtain rfl := Option.some.inj (body.symm.trans body')
      obtain rfl := Option.some.inj (state.symm.trans state')
      have old := keptIn z hz valid
      obtain ⟨witness, holds⟩ := RowShares.witness_of_shared shared.1 old valid
      obtain rfl := Option.some.inj (root.symm.trans holds.1.1)
      exact SharesKept.surviving_clear (c := ctxAt R.tc (R.pr fn) b j) decl hz valid holds
        (WaitingKept.state_paths reach body state z old witness.loc holds.1.2.2.1).1 ranges' receives.stack outside
    obtain ⟨o, track⟩ := Creation.tracked_unused (u := x.store) (t := x.trace) fun r z ts hz targets => by
      obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt reach _ _ _ (dropped_root _ _ hz) targets
      refine ⟨i, ?_⟩
      show lastBind ((m.trace ++ J.toArray) ++ E.toArray) r = _
      rw [last_quiet E _ quietE, last_quiet J _ quietJ]
      exact last
    have install : Creation.Installed o g.act name x.store (commit n e).store x.trace v :=
      ⟨set, track, outside, receives.user⟩
    have types : R.rootTy st.frames (commit n e).store = R.rootTy st.frames x.store :=
      WaitingCreate.landed_types reach mem hfr rfl point body (by simp [Body.isOwn, decl]) put
    have order := StackOrder.activationOrder reach mem
    rw [hfr] at order
    have older : ∀ z ∈ rest, z.act.2 < g.act.2 := fun z hz => ((List.pairwise_cons.mp order).1 z hz).2
    have refs : ∀ r z ts, (r, z) ∈ x.store.roots → z.targets = some ts →
        ∃ a y, r = .binding a y ∧ ExitFacts.rootsOf ts z.support (ExitFacts.accessible a) :=
      fun _ _ _ hz targets => StackOrder.refsIn reach (dropped_mem _ _ _ hz) targets
    have top : frameAgrees R.tc (R.val m g) (commit n e).store (commit n e).trace
        (R.rootTy st.frames (commit n e).store) b g.act [] []
        ((writeEffect (ctxAt R.tc (R.pr fn) b j) a (wholeOf name)).bind name) = true := by
      rw [types]
      exact ConsumeKeeps.frameAgrees_valid (fun _ hq => hq) reorder
        (install.agrees receives fit (Creation.wholeTargets_of_clear good (fun _ away => away) clear) before W.strand W.origin rfl)
    refine ⟨allAgree_replaced hfrom strands (xid.trans sid) (Strand.awaited_run runs) fun _ => ?_,
      X, _, _, own, stack, rfl, .inl ⟨runs, fn, j, b, _, _, _, _, point, body, left, top⟩⟩
    refine StackNext.along hfrom hfr (cs := g.children) own stack point body atNode nextAt edge left top ?_
    · refine ConsumeKeeps.suspendedAgree_valid (x := y) (y := commit n e) rfl reorder rest [] g ?_
      refine localWriteBelow (R := R) (x := x) (s := s) (a := W.origin) (name := name) (v := v)
        (d := Place.binding g.act name) (extra := []) (fun _ no => by cases no) rfl receives.user set rfl
        (.of_accessible refs _) (.of_accessible refs _) (fun r z ts hz targets => ?_) ranges' types older below
      have track' := track.push W quietW
      by_cases here : r = .binding g.act name
      · have now : (commit n e).store.root? r = some z := hz
        rw [here, set, Store.root?_setRoot_self] at now
        cases now
        cases targets
      · have now : (commit n e).store.root? r = some z := hz
        rw [set, Store.root?_setRoot_other _ _ here] at now
        exact (track'.refs r z ts now targets).2

end OtherSteps

open OtherSteps in
/-- Every step of a strand that owes nothing and runs no row keeps the
invariant. -/
theorem otherStepsAgree : OtherStepsAgree := by
  intro C P Ty _ _ R m m' s st hfrom hp hrow runs
  have reach := hfrom.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hfrom.2.2.1
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  rcases shape.mode with hm | ⟨g, rest, ids, next, hfr, hm, joins⟩ |
      ⟨g, rest, o, hd, seen, next, hfr, hm, free, waits⟩ | ⟨g, rest, k, dest, writes, produced, _, hm⟩
  · exact (hrow ⟨hm, row_of_stepFrom hfrom hp hm⟩).elim
  · exact (joining_agrees hfrom hp hfr hm joins).1
  · exact (atomic_agrees hfrom hp hfr hm free waits).1
  · exact (runs ⟨_, _, _, _, _, hm⟩).elim

/-! ## The rows that end at a wait or start one -/

/-- The row that starts a strand keeps the invariant. -/
theorem startStepAgrees : StartStepAgrees :=
  startStepAgrees_of_obligations rowEventsAgreeShared otherStrandsAgree

/-- The row that joins strands keeps the invariant. -/
theorem joinStepAgrees : JoinStepAgrees :=
  joinStepAgrees_of_obligations otherStrandsAgree

/-- The row that gives a further handle keeps the invariant. -/
theorem shareStepAgrees : ShareStepAgrees :=
  shareStepAgrees_of_obligations rowEventsAgreeShared otherStrandsAgree

/-- The row that begins an atomic statement keeps the invariant. -/
theorem atomicBeginStepAgrees : AtomicBeginStepAgrees :=
  atomicBeginStepAgrees_of_obligations rowEventsAgreeShared otherStrandsAgree

/-- The row that ends an atomic statement keeps the invariant. -/
theorem atomicEndStepAgrees : AtomicEndStepAgrees :=
  atomicEndStepAgrees_of_obligations rowEventsAgreeShared otherStrandsAgree

end Kernel
