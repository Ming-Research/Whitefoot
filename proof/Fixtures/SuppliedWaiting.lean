import Fixtures.SuppliedFrame
import Fixtures.CalleeNames
import Fixtures.SuppliedCallTesting
import Whitefoot.OwnProofs.SuppliedResults
import Whitefoot.TypeProof.Storage

/-!
# Waiting across linked library steps

A write through the window changes its contents but leaves the saved
references pointing at it. A pending close needs a typed receiver even
though the frame at the continuation has no source node.
-/

namespace SuppliedWaiting

open Kernel Kernel.Prelude Fixture CallForms SuppliedCallStates

local instance : DecidableEq Ty := Ty.decEq

/-- The only roots allowed to change are the caller's window and the
callee's owned argument. Checking both lists includes newly added roots. -/
private def fixed (act upper : ActId) (r : Root) : Bool :=
  r != .binding act (binderName "w" [0]) && r != .binding upper "value"

private def footprint (s t : Store) (keep : Root → Bool) :=
  (s.roots ++ t.roots).all fun (r, _) => !keep r || t.root? r == s.root? r

private theorem footprintSound {s t : Store} {keepRoot : Root → Bool} (ok : footprint s t keepRoot = true) :
    ∀ r, keepRoot r = true → t.root? r = s.root? r := by
  intro r keep
  have present : ∀ v, (r, v) ∈ s.roots ++ t.roots → t.root? r = s.root? r := by
    intro v mem
    simpa [keep] using List.all_eq_true.mp ok _ mem
  cases hs : s.root? r with
  | some v => exact (present v (List.mem_append_left _ (StrandLocal.mem_of_root? hs))).trans hs
  | none =>
    cases ht : t.root? r with
    | none => rfl
    | some v => exact ht.symm.trans ((present v (List.mem_append_right _ (StrandLocal.mem_of_root? ht))).trans hs)

private def sourceNames := !machineName (binderName "w" [0]) && !machineName "value"

private theorem machineFixed (ok : sourceNames = true) (act upper : ActId) (x : String) (h : machineName x = true) :
    fixed act upper (.binding act x) = true := by
  simp only [sourceNames, Bool.and_eq_true, Bool.not_eq_true'] at ok
  have w : x ≠ binderName "w" [0] := by
    intro eq
    subst x
    exact Bool.false_ne_true (ok.1.symm.trans h)
  have v : x ≠ "value" := by
    intro eq
    subst x
    exact Bool.false_ne_true (ok.2.symm.trans h)
  simp [fixed, w, v]

private def holdersKept (s t : Store) (act : ActId) (a : AState Ty) :=
  a.holders.all fun z => z.invalid.isSome ||
    t.root? (.binding act z.name) == s.root? (.binding act z.name)

private def savedKept (s t : Store) (upper : ActId) (b : Body Ty) :=
  b.row.all fun e => e.cat != .writes ||
    t.root? (.binding upper (entryName e.path.param)) == s.root? (.binding upper (entryName e.path.param))

/-- Carry the same edge through a row by checking only the roots used by
the preservation lemma. No waiting test is run on the output store. -/
def keepWait {C P : Type} {R : SeqRun C P Ty} {m : Machine P} {g f : Frame P}
    {edge : Option WaitEdge} (n : Machine P) (old : R.WaitsHeldAt m g f edge) :
    Option (PLift (R.WaitsHeldAt n g f edge)) :=
  let keep : Root → Bool := fun
    | .binding act x => act == g.act && machineName x
    | _ => false
  match point : R.nodeOf g.point, target : R.nodeOf.functionAt f.point with
  | some (fn, r), some fa =>
    match body : R.prog[fn]?, above : R.prog[fa]? with
    | some b, some ba =>
      match state : (analyzeBody R.tc (R.pr fn) b).pass.ins[r]? with
      | some (some a) =>
        if h : footprint m.store n.store keep then
          if hh : holdersKept m.store n.store g.act a then
            if hs : savedKept m.store n.store f.act ba then
              some ⟨Kernel.SuppliedWaiting.waitsAt (R := R) (m := m) (n := n) (g := g) (f := f)
                point target body above state
                (fun x named => footprintSound h _ (by simp [keep, named]))
                (fun z mem valid => by simpa [valid] using List.all_eq_true.mp hh z mem)
                (fun e mem written => by simpa [written] using List.all_eq_true.mp hs e mem) old⟩
            else none
          else none
        else none
      | _ => none
    | _, _ => none
  | _, _ => none

private def noProof : Nat → Nat → Query Ty → Bool := fun _ _ _ => false

/-- The caller fragment ends at the discard continuation. Position zero
initializes the window and position one may name a reference to it. -/
private def windowBody (ref : Option String) (dest : String) : Body Ty :=
  let w := binderName "w" [0]
  let p : RPlace Ty := match ref with
    | some x => ⟨.binding x, [.deref]⟩
    | none => wholeOf w
  let writes : List (RPlace Ty) := [⟨p.root, p.steps ++ [.measure Layout.len]⟩, ⟨p.root, p.steps ++ [.part slots1 .next]⟩]
  let bind := ref.toList.map fun x => Ev.formRef x (wholeOf w)
  { locals := [(w, slots1, .own), (dest, .unit, .own)] ++ ref.toList.map fun x => (x, slots1, .ref)
    nodes := [{ evs := [.init w (.op slots1 [])], succ := [1] },
      { evs := bind ++ [.call 1 [.ref p, .own (.lit (codeV 7))] writes [dest] false], succ := [2] }, {}] }

private def proveWait (tc : TypeCells Ty) (s t : Store) (act upper : ActId) (dests : List Place)
    (b ba : Body Ty) (a : AState Ty)
    (state : (analyzeBody tc (noProof 0) b).pass.ins[2]? = some (some a)) :
    Option (PLift (waitsHeld tc [b, ba] noProof t 0 2 act 1 upper dests = true)) :=
  if names : sourceNames then
    if hm : footprint s t (fixed act upper) then
      if hh : a.holders.all (fun z => z.invalid.isSome || fixed act upper (.binding act z.name)) then
        if hs : ba.row.all (fun e => e.cat != .writes || fixed act upper (.binding upper (entryName e.path.param))) then
          if old : waitsHeld tc [b, ba] noProof s 0 2 act 1 upper dests then
            some ⟨Kernel.SuppliedWaiting.waits (fixed := fun r => fixed act upper r = true)
              (b := b) (ba := ba) rfl rfl state
              (footprintSound hm) (machineFixed names act upper)
              (fun z mem valid => by simpa [valid] using List.all_eq_true.mp hh z mem)
              (fun e mem written => by simpa [written] using List.all_eq_true.mp hs e mem) old⟩
          else none
        else none
      else none
    else none
  else none

open SuppliedFrame in
private def fullCaller (input : ChapterInput) (s t : Store) (tr tr' : History)
    (act upper : ActId) (dest : String) (b ba : Body Ty) (a : AState Ty)
    (state : (analyzeBody input.cells (noProof 0) b).pass.ins[2]? = some (some a)) :
    Option (PLift (frameAgrees (fun _ => false) input.cells (fun _ => 0) t tr' (types b act) b act
      [Place.binding act dest] [] a = true ∧
      waitsHeld input.cells [b, ba] noProof t 0 2 act 1 upper [Place.binding act dest] = true ∧
      pendingPosition input.cells t (types b act) .unit (Place.binding act dest) = true)) := do
  let d := Place.binding act dest
  let w := binderName "w" [0]
  if ok : check input.cells s t tr' b act w dest a slots1 then
    if apart : act ≠ upper then
      if res : ba.results[0]? = some Ty.unit then
        if old : frameAgrees (fun _ => false) input.cells (fun _ => 0) s tr (types b act) b act [d] [] a then
          if held : waitsHeld input.cells [b, ba] noProof s 0 2 act 1 upper [d] then
            if pos : pendingPosition input.cells s (types b act) .unit d then
              have law : LawfulCells input.cells := actualCells_lawful input.inv L3.segmentOps.lengths
              have edits := carries (tr := tr) law ok
              have moved := Kernel.SuppliedWaiting.caller (b := b) (ba := ba) rfl rfl state edits.1
                (fun e _ _ => .inl (by
                  change Root.binding upper (entryName e.path.param) ≠ .binding act w
                  simp [Ne.symm apart]))
                (fun q h => by obtain rfl := List.mem_singleton.mp h; exact ⟨dest, rfl⟩)
                old held (by
                  intro i q h
                  cases i with
                  | zero => cases h; exact ⟨_, res, pos⟩
                  | succ i => simp at h) edits.2
              have ready : pendingPosition input.cells t (types b act) .unit d = true := by
                obtain ⟨ty, eq, typed⟩ := moved.2.2.1 0 d rfl
                cases Option.some.inj (eq.symm.trans res)
                exact typed
              some ⟨moved.1, moved.2.1, ready⟩
            else none
          else none
        else none
      else none
    else none
  else none

private def callerChecks (p : Prog) (ref : Option String) (m : Machine SourcePt) (out : Store) (tr : History)
    (f g : Frame SourcePt) : Bool := Id.run do
  let pos := if ref.isSome then [2] else [1]
  let name := hiddenName "result" pos
  let dest := Place.binding g.act name
  let some app := p.spec? "place_back#1" | return false
  let tc := p.input.cells
  let b := windowBody ref name
  let ba : Body Ty := {
    params := app.fn.boundary.bodyParams, results := app.fn.boundary.results
    row := [⟨.writes, ⟨"window", [.measure Layout.len]⟩⟩, ⟨.writes, ⟨"window", []⟩⟩] }
  let a? := (analyzeBody tc (noProof 0) b).pass.ins[2]?
  match eq : a? with
  | some (some a) =>
    let rt := SuppliedFrame.types b g.act
    let wrong := out.setRoot (.binding f.act (entryName "window")) none
    return g.point.pos == pos && g.point.phase == 15 && f.dests == [dest] &&
      app.fn.boundary.row == [⟨.writes, "window", [.measure "len"], false⟩,
        ⟨.writes, "window", [.part .next], false⟩] &&
      (fullCaller p.input m.store out m.trace tr g.act f.act name b ba a eq).isSome &&
      !pendingPosition tc out rt .unit (Place.binding g.act (binderName "w" [0])) &&
      (proveWait tc m.store out g.act f.act f.dests b ba a eq).isSome &&
      !(fullCaller p.input m.store wrong m.trace tr g.act f.act name b ba a eq).isSome &&
      !(proveWait tc m.store wrong g.act f.act f.dests b ba a eq).isSome &&
      !savedKept m.store wrong f.act ba && holdersKept m.store wrong g.act a &&
      ref.all fun x =>
        let changed := out.setRoot (.binding g.act x) none
        a.holders.any (fun z => z.name == x && z.invalid.isNone) &&
        !(fullCaller p.input m.store changed m.trace tr g.act f.act name b ba a eq).isSome &&
        !(proveWait tc m.store changed g.act f.act f.dests b ba a eq).isSome &&
        !holdersKept m.store changed g.act a && savedKept m.store changed f.act ba &&
        changed.get? (Place.binding f.act "window") == out.get? (Place.binding f.act "window")
  | _ => return false

private def returnedStore (p : Prog) (m : Machine SourcePt) (st : Strand SourcePt)
    (f g : Frame SourcePt) (d : Place) (es : List RowEvent) :
    Option { n : Machine SourcePt // n.store.get? (st.reached d) = some (.owned .unit) } :=
  if to : f.dests = [d] then
    let acc := RowEvent.accesses es
    match step : applyControl p.env m st f [g] (.ret [.unit]) acc
        ((acc.filter Access.shared).map fun _ => Effect.shared) with
    | .next n _ => some ⟨n, (Kernel.SuppliedWaiting.returned to step).1⟩
    | _ => none
  else none

/-- Check the entering and returning edges of the same window edit. -/
def windowEditAt (p : Prog) (holder : Option String) (l : Linked) (ms : List (Machine SourcePt)) : Bool :=
  ((ms.zip (ms.drop 1)).zip (ms.drop 2)).any fun ((before, m), n) => m.strands.any fun st =>
    match st.frames with
    | [f, g] =>
      let q := Place.binding g.act (binderName "w" [0])
      let slot := q.below (Layout.slotPath 0)
      let len := q.below [Layout.len]
      let entered := (before.strand? st.id).any fun x =>
        match x.frames with
        | [source] =>
          match rowOf l before st.id source with
          | some (.ok _ _ (.call entry args dests resume)) =>
            source.act == g.act && source.point.fn == g.point.fn &&
            pointOf entry == f.point && pointOf resume == g.point && dests == f.dests &&
            CalleeNames.calledAt l source.point.fn f.point == ["place_back#1"] &&
            args.lookup "window" == m.store.get? (Place.binding f.act "window") &&
            args.lookup "value" == some (.owned (codeV 7)) &&
            holder.all fun x => before.store.get? (Place.binding source.act x) == args.lookup "window"
          | _ => false
        | _ => false
      entered && f.point == suppliedPt 1 && f.dests.length == 1 && g.point.fn == "main" &&
        match rowOf l m st.id f with
        | some (.ok out es (.ret [.unit])) =>
          let kept := fun (d : Place) =>
            (m.store.get? d).any fun h => h.targets == some [q] && out.get? d == some h
          ((RowEvent.accesses es).filter (·.writes)).map (·.place) == [slot, len] &&
          m.store.get? len == some (.owned (.int 64 false 0)) &&
          out.get? len == some (.owned (.int 64 false 1)) && out.get? slot == some (.owned (codeV 7)) &&
          kept (Place.binding f.act "window") && kept (Place.binding f.act (entryName "window")) &&
          (holder.all fun x => kept (Place.binding g.act x)) && callerChecks p holder m out (m.afterRow st.id out es).trace f g &&
          f.dests.any fun d =>
            (returnedStore p (m.afterRow st.id out es) { st with steps := st.steps + 1 } f g d es).any fun y =>
              y.val.store.roots == n.store.roots && n.store.get? d == some (.owned .unit)
        | _ => false
    | _ => false

private def windowEdit (p : Prog) (holder : Option String) : Bool :=
  p.linked.any fun l => windowEditAt p holder l (p.run l)

#guard windowEdit (placing 1) none
#guard windowEdit SuppliedCallTesting.byVariable (some (binderName "r" [1]))

private def closeReceiver (p : Prog) : Option (Bool × Bool) := do
  let l ← p.linked
  (p.run l).findSome? fun m => m.strands.findSome? fun st =>
    match st.frames, st.pending, st.resultTo with
    | [f], [.endOfLife o (some r)], some _ =>
      if (CalleeNames.layoutOf l).supplied f.point == some "shared_close#1" &&
          r == resultPlace f.act && m.store.get? r == some (.owned (.agg false 0 .nil)) &&
          m.store.get? ⟨.state o, []⟩ == some (.owned (codeV 5)) then
        let fits := fun (u : Machine SourcePt) => Kernel.SuppliedWaiting.receiverFit p.input.cells (.int 8 false) u st
        let wrong := m.store.setRoot (.state o) (some (.owned .unit))
        let badReceiver := m.store.setRoot r.root none
        let rejectsCount := (m.obj? o).any fun ob => !fits (m.setObj o { ob with handles := 1 })
        some (fits m && !fits { m with store := badReceiver } && rejectsCount, fits { m with store := wrong })
      else none
    | _, _, _ => none

private def receiverAnswers := (forms.find? (·.what == "a started close")).bind closeReceiver

#guard receiverAnswers.map Prod.fst == some true
#guard receiverAnswers.map Prod.snd == some false

/-- A successful trial supplies the same object and state lookups as
the transition theorem, including the activation of the receiver. -/
private def handBack (p : Prog) (m : Machine SourcePt) (st : Strand SourcePt) (o : ObjId) :
    Option (Machine SourcePt) := do
  match frames : st.frames with
  | [f] =>
    let r := resultPlace f.act
    match queue : st.pending with
    | [.endOfLife id (some dest)] =>
      if same : (id, dest) = (o, r) then
        have owed : st.pending = [.endOfLife o (some r)] := by
          rw [queue, (Prod.mk.inj same).1, (Prod.mk.inj same).2]
        if fit : Kernel.SuppliedWaiting.receiverFit p.input.cells (.int 8 false) m st then
          if value : m.store.get? ⟨.state o, []⟩ = some (.owned (codeV 5)) then
            match step : pendingStep m { st with steps := st.steps + 1, pending := [] } (.endOfLife o (some r)) with
            | .next n _ =>
              have moved := Kernel.SuppliedWaiting.pending frames owed fit value step
              let checked : { u : Machine SourcePt // u.store.root? (.state o) = none ∧
                  u.store.get? r = some (Held.owned (codeV 5)).received } := ⟨n, moved.2.2⟩
              let tx := SuppliedCallStates.optional (.int 8 false)
              if result : closeResult p.input.cells tx (.int 8 false) then
                if straight : r.redirectBy st.reach.redirect = r then
                  match ran : execRow st.reach (takeResult (P := SourcePt) f.act) n.store [] with
                  | .ok out _ ctl =>
                    have taken := Kernel.SuppliedWaiting.pendingTake frames owed fit value step result straight ran
                    let consumed : PLift (fitsTy p.input.cells tx (Delivery.some_ (codeV 5)) = true ∧
                        ctl = .ret [Delivery.some_ (codeV 5)] ∧ out.get? r = none) := ⟨taken.2⟩
                    if (some consumed).isSome then some checked.val else none
                  | _ => none
                else none
              else none
            | _ => none
          else none
        else none
      else none
    | _ => none
  | _ => none

private def joinedStore (m : Machine SourcePt) (parent : Strand SourcePt) (i : StrandId)
    (d : Place) (v : Held) : Option { n : Machine SourcePt // n.store.get? d = some v } :=
  let before := m.emit parent.id [.join i]
  match found : before.strand? i with
  | some child =>
    if to : child.resultTo = some d then
      if got : child.result = some v then
        if straight : d.redirectBy parent.reach.redirect = d then
          match step : joinResults before parent.id parent.reach [i] with
          | .ok n => some ⟨n, (Kernel.SuppliedWaiting.joined found to got straight step).1⟩
          | _ => none
        else none
      else none
    else none
  | _ => none

/-- Read the parent activation, argument, instance and result binding from
the source row that actually started this child. -/
private def startOf (l : Linked) (m n : Machine SourcePt) (s : StrandId) (d : Place)
    (entry : SourcePt) (o : ObjId) : Option (ActId × String) := do
  let parent ← m.strand? []
  let [g] := parent.frames | none
  let some (.ok _ _ (.start e args (some q) next none)) := rowOf l m [] g | none
  let .binding act x := q.root | none
  let after ← n.strand? []
  let [g'] := after.frames | none
  let child ← n.strand? s
  let [f] := child.frames | none
  guard (g.point.fn == "main" && g.act == act && g'.act == act && g'.point == pointOf next &&
    g'.children.contains s && q == Place.binding act x && q == d && child.resultTo == some q &&
    f.point == entry && pointOf e == entry && f.act == (s, 0) &&
    CalleeNames.calledAt l g.point.fn entry == ["shared_close#1"] &&
    args.lookup "shared" == some (.owned (.handle o)) &&
    m.store.get? (Place.binding act (binderName "h" [0])) == some (.owned (.handle o)) &&
    n.store.get? (Place.binding act (binderName "h" [0])) == none)
  return (act, x)

open SuppliedFrame in
private def parentStep (p : Prog) (m n : Machine SourcePt) (act : ActId) (x : String) : Bool := Id.run do
  let some before := m.strand? [] | return false
  let some after := n.strand? [] | return false
  let [g] := before.frames | return false
  let [g'] := after.frames | return false
  let h := binderName "h" [0]
  let some app := p.spec? "shared_close#1" | return false
  let [("shared", handle, .own)] := app.fn.boundary.bodyParams | return false
  let [ty] := app.fn.boundary.results | return false
  unless handle == shared (.int 8 false) && ty == SuppliedCallStates.optional (.int 8 false) do return false
  let d := Place.binding act x
  let tc := p.input.cells
  let b : Body Ty := {
    locals := [(h, handle, .own), (x, ty, .own)]
    nodes := [{ evs := [.init h (.op handle [])], succ := [1] },
      { evs := [.start 1 [.use (wholeOf h) .move] (some x)], succ := [2] },
      { evs := [.joinOne x], succ := [3] }, {}] }
  let some (some a) := (analyzeBody tc (noProof 0) b).pass.ins[2]? | return false
  unless g.act == act && g'.act == act && g.point.fn == "main" && g'.point.fn == "main" do return false
  if live : a.live = [] then
    if refs : a.holders = [] then
      if roots : n.store.activationRoots act = m.store.activationRoots act then
        if same : (n.store.activationRoots act).all (fun r => n.store.root? r == m.store.root? r) then
          if empty : n.store.get? d = none then
            if passed : passedRefsOutside n.store act then
              if ranges : rangesWellFormed n.store then
                if old : frameAgrees (fun _ => false) tc (fun _ => 0) m.store m.trace (types b act) b act [d] [] a then
                  if pos : pendingPosition tc m.store (types b act) ty d then
                    have kept := SuppliedFrame.parent (b := b) (tr' := n.trace) (dest := x)
                      rfl rfl live refs roots (fun r mem => beq_iff_eq.mp (List.all_eq_true.mp same r mem))
                      empty passed ranges old pos
                    let proof : PLift (frameAgrees (fun _ => false) tc (fun _ => 0) n.store n.trace (types b act) b act [d] [] a = true ∧
                        pendingPosition tc n.store (types b act) ty d = true) := ⟨kept⟩
                    return (some proof).isSome
  return false

/-- Replay the control of the actual supplied row with its accesses.
Use the control theorem both with a surviving alias and at count one. -/
private def closed (p : Prog) (l : Linked) (m n : Machine SourcePt) (st : Strand SourcePt)
    (o : ObjId) : Bool := Id.run do
  let f :: rest := st.frames | return false
  let some (.ok out es (.close h d next)) := rowOf l m st.id f | return false
  let own := Place.binding f.act "shared"
  let r := resultPlace f.act
  unless h == own && d == r do return false
  let u := m.afterRow st.id out es
  let acc := RowEvent.accesses es
  let x := { st with steps := st.steps + 1 }
  match found : u.strand? x.id, quiet : x.pending, obj : u.obj? o with
  | some _, [], some ob =>
    if arg : x.reached own = own then
      if dst : x.reached r = r then
        if handle : u.store.get? own = some (.owned (.handle o)) then
          if empty : u.store.get? r = some (.owned (.agg false 0 .nil)) then
            if kind : ob.kind = .shared then
              if live : ob.live then
                if value : u.store.get? ⟨.state o, []⟩ = some (.owned (codeV 5)) then
                  if typed : fitsTy p.input.cells (.int 8 false) (codeV 5) then
                    match step : applyControl p.env u x f rest (.close own r (pointOf next)) acc
                        ((acc.filter Access.shared).map fun _ => Effect.shared) with
                    | .next after _ =>
                      have proof := Kernel.SuppliedWaiting.closeControl (x := "shared") found quiet arg dst
                        (by decide) handle empty obj kind live value typed step
                      let consumed : { v : Machine SourcePt // v.store.get? own = none ∧
                        v.store.get? r = some (.owned (.agg false 0 .nil)) } :=
                        ⟨after, proof.2.1, proof.2.2.1⟩
                      return consumed.val.store.roots == n.store.roots &&
                        (n.strand? x.id).any fun y => y.frames.head?.any fun g =>
                          g.point == pointOf next && g.act == f.act
                    | _ => return false
    return false
  | _, _, _ => return false

/-- Re-run the linked continuation and the child's actual return
control before comparing the next machine. The parent must receive
nothing until its join. -/
private def finishClose (p : Prog) (l : Linked) (m n : Machine SourcePt)
    (st : Strand SourcePt) (dest : Place) (expected : Held) : Bool := Id.run do
  let [f] := st.frames | return false
  let some (.ok out events (.ret [v])) := rowOf l m st.id f | return false
  let r := resultPlace f.act
  unless Held.owned v == expected && m.store.get? r == some expected && (out.get? r).isNone &&
      (n.store.get? dest).isNone do return false
  let [access] := RowEvent.accesses events | return false
  unless access.kind == .consume && access.place == r do return false
  let before := m.afterRow st.id out events
  let x := { st with steps := st.steps + 1 }
  if child : x.id ≠ [] then
    if to : x.resultTo = some dest then
      match step : applyControl p.env before x f [] (.ret [v]) [access]
          (([access].filter Access.shared).map fun _ => Effect.shared) with
      | .next after _ =>
        let checked : { u : Machine SourcePt // u = (before.lastReturn x.id f.act).setStrand
            { x with completed := true, frames := [], result := some (.owned v) } } :=
          ⟨after, Kernel.SuppliedWaiting.completed child to step⟩
        return checked.val.store.roots == n.store.roots &&
          (checked.val.strand? st.id).any fun done => done.completed && done.frames.isEmpty &&
            done.result == some expected && done.resultTo == some dest
      | _ => return false
  return false

/-- Check the waiting parent and the receiver through delivery on the given run. -/
def closeTraceAt (p : Prog) (l : Linked) (ms : List (Machine SourcePt)) : Option Bool := do
  let edges := ms.zip (ms.drop 1)
  let name := "shared_close#1"
  let lay := CalleeNames.layoutOf l
  let entry ← lay.entry name
  let (s, f, dest, o) ← ms.findSome? fun m => m.strands.findSome? fun st =>
    match st.frames, st.pending, st.resultTo with
    | [f], [.endOfLife o (some r)], some d =>
      if lay.supplied f.point == some name && r == resultPlace f.act then some (st.id, f, d, o) else none
    | _, _, _ => none
  let (act, binder) ← edges.findSome? fun (m, n) => startOf l m n s dest entry o
  let v := (Held.owned (codeV 5)).received
  let receiver := resultPlace f.act
  let pending := fun (x : Strand SourcePt) => match x.pending with
    | [.endOfLife id (some r)] => id == o && r == receiver
    | _ => false
  let atPoint := fun (x : Strand SourcePt) q => match x.frames with
    | [g] => g.act == f.act && g.point == q && g.dests.isEmpty && x.resultTo == some dest
    | _ => false
  let edge := fun (test : Machine SourcePt → Strand SourcePt → Machine SourcePt → Strand SourcePt → Bool) =>
    edges.any fun (m, n) => (m.strand? s).any fun x => (n.strand? s).any fun y => test m x n y
  let waiting := (edges.dropWhile fun (m, _) => (m.strand? s).isNone).takeWhile
    fun (_, n) => (n.store.get? dest).isNone
  let allParents := !waiting.isEmpty && waiting.all fun (m, n) =>
    (m.store.get? dest).isNone && parentStep p m n act binder
  return allParents && !s.isEmpty && entry != f.point && lay.supplied entry == some name &&
    (edge fun m x n y => atPoint x entry && x.pending.isEmpty && atPoint y f.point && pending y &&
      closed p l m n x o && (m.obj? o).any (·.handles == 1) && Kernel.SuppliedWaiting.receiverFit p.input.cells (.int 8 false) n y) &&
    (edge fun m x n y => pending x && atPoint x f.point && atPoint y f.point && y.pending.isEmpty &&
      (handBack p m x o).any fun w =>
        w.store.roots == n.store.roots && n.store.get? receiver == some v &&
        (n.obj? o).any (!·.live)) &&
    (edge fun m x n y => atPoint x f.point && x.pending.isEmpty && m.store.get? receiver == some v &&
      finishClose p l m n x dest v && !finishClose p l m n x dest (.owned (.agg false 0 .nil)) &&
      y.completed && y.frames.isEmpty && y.result == some v && y.resultTo == some dest) &&
    edges.any fun (m, n) => (m.strand? s).any fun x =>
      x.completed && x.result == some v && m.store.get? dest == none && n.store.get? dest == some v &&
      (m.strand? []).any fun parent =>
        match parent.mode with
        | .joining [i] [] next =>
          i == s && (joinedStore m parent i dest v).any fun joined =>
            (joined.val.dropActivations [(i, 0)]).store.roots == n.store.roots &&
            (n.strand? []).any fun resumed =>
              match resumed.mode, resumed.frames with
              | .run, [top] => top.act == act && top.point == next
              | _, _ => false
        | _ => false

private def closeTrace (p : Prog) : Option Bool := do
  let l ← p.linked
  closeTraceAt p l (p.run l)

#guard (forms.find? (·.what == "a started close")).bind closeTrace == some true

private def withAlias : Prog :=
  { what := "close while an alias lives"
    text := FirstCaseCorners.textOf (mainOf ["  let h = shared_new::<u8>(value: 5_u8);",
      "  let a = shared_share::<u8>(shared: &h);", "  let r = shared_close::<u8>(shared: move h);",
      "  let t = shared_close::<u8>(shared: move a);", exits "0_u8"] " waits")
    picks := ["shared_new", "shared_share", "shared_close", "shared_close"].map (·, [.int 8 false], [])
    env := ends 0 0 }

#guard withAlias.linked.any fun l =>
  let ms := withAlias.run l
  (ms.zip (ms.drop 1)).any fun (m, n) => (m.strand? []).any fun x => (n.strand? []).any fun y =>
    match x.frames, y.frames with
    | [f, _], [g, _] =>
      f.point == suppliedPt 2 && g.point == { suppliedPt 2 with phase := 1 } && f.act == g.act &&
      closed withAlias l m n x ([], 0) && y.pending.isEmpty && n.store.get? (resultPlace f.act) == some (.owned (.agg false 0 .nil)) &&
      (m.obj? ([], 0)).any (·.handles == 2) && (n.obj? ([], 0)).any (fun ob => ob.handles == 1 && ob.live)
    | _, _ => false

/-- A projected return cannot deliver another object of the same
type in place of the one held at the start of this turn. -/
example {C P : Type} [Code C P] {c : C} {p : P} {env : Env}
    {m n : Machine (InOrder.Point P)} {s : StrandId} {st : Strand (InOrder.Point P)}
    {f g : Frame (InOrder.Point P)} {rest : List (Frame (InOrder.Point P))} {d : Place}
    {o other : ObjId} (different : o ≠ other)
    (found : m.strand? s = some st) (pending : st.pending = []) (mode : st.mode = .run)
    (frames : st.frames = f :: g :: rest) (to : f.dests = [d]) (pt : f.point = .own p)
    (resume : Code.rowAt c p f.act = takeResult f.act)
    (got : m.store.get? ((resultPlace f.act).redirectBy st.reach.redirect) = some (.owned (.handle o)))
    (step : stepBy (InOrder.Program.mk c) env m s = some n) :
    n.store.get? (st.reached d) ≠ some (.owned (.handle other)) := by
  have actual := Kernel.SuppliedWaiting.resume_step (c := InOrder.Program.mk c) found pending mode frames to
    (by rw [pt]; exact InOrder.takeResult_row resume) got step
  intro wrong
  exact different (Owned.handle.inj (Held.owned.inj (Option.some.inj (actual.symm.trans wrong))))

#print axioms Kernel.SuppliedWaiting.resume_delivery
#print axioms Kernel.SuppliedWaiting.resume_step

end SuppliedWaiting
