import Whitefoot.Prelude.Storage
import Whitefoot.SafetyProof.SourceValues
import Fixtures.MemberEntry

namespace Probe.LaunchValues
open Kernel Kernel.MemberEntry Kernel.CallProof

/-- The selected child's id counts prior starts, while its argument index
is local to this batch. Later children must leave this binding valid. -/
example {P : Type} (m : Machine P) (s o : StrandId) (r : StrandReach)
    (pt : P) (base : RunBase) (p : Place) (recOn : m.record = true) :
    refValid (startMembers m s o 3 [] r 7
      [(pt, [("r", Held.range base [])]), (pt, [("r", Held.ref p)])]).1.trace
      (.binding (o ++ [(m.counts o).started], 0) "r") = true := by
  exact batchArgument m s o 3 [] r 7
    [(pt, [("r", Held.range base [])]), (pt, [("r", Held.ref p)])] recOn 0
    (pt, [("r", Held.range base [])]) rfl "r" (.range base []) [] (by simp) rfl

example {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (a : AState Ty) (w : Ty)
    (x : RPlace Ty) (xl t : Loc Ty) (h : Holder Ty)
    (direct : c.body.rowCalls.contains c.node = true)
    (atWindow : xl ∈ resolve a x) (inside : intoWindow c w xl t = true)
    (target : t ∈ h.targets) (ok : h.invalid = none) :
    h ∉ (endWindowRefs c a x w (callKeeps c a .removes)).holders :=
  directRemoval c a x w xl t h direct atWindow inside target ok

example (act : ActId) (old latest : Place) :
    (bindArgs {} act [("r", .ref old), ("r", .ref latest)]).root? (.binding act "r") =
      some (.ref latest) := by
  exact lastArgument {} act [("r", .ref old)] "r" (.ref latest) [] (by simp)

example (p newer older : Place) :
    Place.redirectBy [((p : CellPlaces), newer), ((p : CellPlaces), older)] p = newer :=
  firstWhole p newer [((p : CellPlaces), older)]

example : (2 : Int) ≤ 2 + (2 : Nat) ∧ (2 : Int) + (2 : Nat) < 5 ∧
    0 ≤ (2 : Int) + (2 : Nat) ∧ (2 : Int) + (2 : Nat) < 2 ^ 64 :=
  indexedBounds 2 5 2 (by decide) (by decide) (by decide)

/-- Apply the indexed result in the source reader, without asking for a
successful child row or any answer about the child's frame. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat}
    {st : Strand SourcePt} {g : Frame SourcePt} {es : List (SourcePt × List (String × Held))}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    {permits : HostPermits} (w : Witness R) (accepts : R.Accepts src) (trusted : R.TrustedBase permits src env start)
    (run : RunTo (R.started src start received) env ms p)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (past : LaunchInputs w src start received run L) :
    BirthValues w src start received run L :=
  launchValues w accepts trusted run L past

end Probe.LaunchValues

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency

private def deniedAt (o : StrandId) : Views Path' :=
  fun origin n => if origin == o then .run (outerView true true) else sites.view origin n

example : (deniedAt [] b 0).permits judge = true ∧
    ¬ PermittedChoice judge (deniedAt []) takeAll := by
  refine ⟨by decide +kernel, fun allowed => ?_⟩
  exact (show (deniedAt [] [] 0).permits judge ≠ true by decide +kernel) (allowed [] 0 rfl)

example : (deniedAt b [] 0).permits judge = true ∧
    ¬ PermittedChoice judge (deniedAt b) takeAll := by
  refine ⟨by decide +kernel, fun allowed => ?_⟩
  exact (show (deniedAt b b 0).permits judge ≠ true by decide +kernel) (allowed b 0 rfl)

private def holder : Root := .binding ([], 0) "selection"
private def copied : Root := .binding ([1], 0) "selection"
private def emptySelection := Held.range w.run []
private def bindEmpty (r : Root) : Event :=
  { strand := [], origin := [], kind := .refBind r [] emptySelection.support }
private def wholeWrite : Event :=
  { strand := [], origin := [], kind := .access { kind := .write, place := w } }

example : refValid #[bindEmpty holder] holder = true ∧
    refValid #[bindEmpty holder, wholeWrite] holder = false ∧
    refValid #[bindEmpty holder, wholeWrite, bindEmpty copied] copied = true ∧
    refValid #[bindEmpty holder, wholeWrite, bindEmpty copied] holder = false ∧
    refValid #[bindEmpty holder, wholeWrite, bindEmpty holder] holder = true ∧
    refValid #[{ strand := [], origin := [], kind := .refBind holder [w] (Held.ref w).support },
      wholeWrite] holder = true ∧
    -- An empty range has no target, but a window operation can end it at its base.
    emptySelection.support.endedBy (.other (fun _ => true)) = true ∧
    emptySelection.support.endedBy (.other (fun _ => false)) = false := by decide +kernel

example : (2 : Int) + (2 : Nat) = 4 ∧ (2 : Int) + (2 : Nat) ≠ 2 ∧
    ¬ 3 < ((5 : Int) - 2).toNat ∧ ((2 : Int) - 2).toNat = 0 ∧
    ((1 : Int) - 2).toNat = 0 := by decide

end Probe.MemberEntryCase

namespace Probe.LaunchValues
open Kernel Kernel.MemberEntry Probe.Concurrency

private def fromOuter : MemberAt :=
  ⟨"f", [], ([],0), [("v", ([],0))], ["kept"],
    [("v", ([],0)), ("kept", ([],0)), ("unused", ([1],0))], []⟩

example : homeIn (some fromOuter) ([1,2],0) "v" = ([],0) ∧
    homeIn (some fromOuter) ([1,2],0) "kept" = ([1,2],0) ∧
    homeIn (some fromOuter) ([1,2],0) "unused" = ([1],0) ∧
    homeIn (some fromOuter) ([1,2],0) "unused" ≠ ([1,2],0) ∧
    fromOuter.inputs = [("%arg.v", Held.ref (Place.binding ([],0) "v"))] := by decide +kernel

private def storage := Place.binding ([],0) "buffer"
private def previous := copyPlace ([1],0) 0
private def fresh := copyPlace ([1,5],0) 1
private def access : StrandReach :=
  { holding := [([],0)], readOnly := true, redirect := [(storage,previous)] }
private def opCell : Cell := ⟨storage, .op (u64V 0) (fun a _ => a), none⟩
private def markCell : Cell := ⟨Place.binding ([],0) "mark", .mark (u64V 8), none⟩
private def launched (cs : List Cell) :=
  Launch.childStrand [3] [1] cs access 5 ((0,0), ([] : List (String × Held)))

example : (launched [markCell, opCell]).reached storage = fresh ∧
    (launched [markCell, opCell]).reached storage ≠ previous ∧
    (launched [markCell, opCell]).reached storage ≠ copyPlace ([1,5],0) 0 ∧
    (launched [markCell, opCell]).reached ⟨storage.root,[2]⟩ = ⟨fresh.root,[2]⟩ ∧
    (launched [markCell]).reached storage = previous ∧
    (launched []).reached markCell.cell = markCell.cell ∧
    (launched []).reach.holding = [([],0)] ∧ (launched []).writes = [] ∧
    opCell.initialCopy = some (.owned (u64V 0)) ∧ opCell.initialCopy ≠ some (.owned (u64V 7)) ∧
    markCell.initialCopy = none := by decide +kernel

-- Clear consumes the filled slot and publishes only the new length.
example (old : Owned) :
    (Prelude.windowEdit winClear [] [.ref storage] [1, 2, 0]).map
      (fun edit => (edit.inputs, edit.finish [old])) =
    some ([(storage.below [Layout.slots, 0], true)],
      some ([(storage.below [Layout.len], u64V 0)], Owned.unit)) := rfl

private def slot (i : Nat) : Place := ⟨storage.root,[i]⟩
private def chosen := Held.ref (slot 1) [storage]

example : (bindArgs {} ([1,5],0) [("r", chosen), ("i", .owned (u64V 2))]).root?
    (.binding ([1,5],0) "r") = some chosen ∧ chosen.targets ≠ some [slot 2] ∧
    chosen.support.selectors = [storage] := by
  exact ⟨lastArgument {} ([1,5],0) [] "r" chosen [("i", .owned (u64V 2))] (by simp),
    by decide +kernel⟩

example : completesState (.binding ([1],0) "r") [⟨.state ([],0),[]⟩] ⟨none,[]⟩
    ⟨[2], .atomicEnd ([],0), [2], false⟩ = false ∧
    completesState (.binding ([1],0) "r") [⟨.state ([],0),[]⟩] ⟨none,[]⟩
      ⟨[1], .atomicEnd ([],0), [1], false⟩ = true := by decide +kernel

end Probe.LaunchValues

namespace Probe.LaunchWindows
open Kernel
local instance : DecidableEq Ty := Ty.decEq

private def window := Ty.prelude "Slots" [Ty.u8] [.lit 2]
private def ctx (direct told : Bool) : Ctx Ty :=
  { tc := L3.actualCells (Inventory.of []) (fun _ => none)
    node := 0
    body := { params := [("w",window,.own)]
              locals := [("empty",Ty.run false Ty.u8,.ref),("whole",window,.ref)]
              rowCalls := if direct then [0] else [] }
    pr := fun _ q => match q with
      | .leLen .. => told
      | .le .. => true
      | _ => false }

private def form (c : Ctx Ty) (st : AState Ty) :=
  evStep c st (.formRange "empty" (wholeOf "w") 0 0)
private def initial (c : Ctx Ty) :=
  (form c (evStep c (entryState c.body) (.formRef "whole" (wholeOf "w"))).1).1
private def removal (c : Ctx Ty) :=
  (evStep c (initial (ctx true true)) (.call 1 [.ref (wholeOf "w")]
    [⟨.binding "w",[.part window .filled]⟩, ⟨.binding "w",[.measure Layout.len]⟩] [] false)).1
private def check (c : Ctx Ty) (a : AState Ty) (x : String) :=
  (placeRejection c a ⟨.binding x,[.deref]⟩).map (·.rule)

#guard check (ctx true true) (initial (ctx true true)) "empty" == none
#guard check (ctx true true) (removal (ctx true true)) "empty" == some "REF-2"
#guard check (ctx true true) (removal (ctx true true)) "whole" == none
-- A new statement can use its entry proof of the new length. At the
-- call itself the old bound does not justify forming a new selection.
private def nextCtx := { ctx true true with node := 1 }
private def afterCall := (passInput nextCtx [removal (ctx true true)] []).1
#guard check nextCtx afterCall "empty" == some "REF-2"
#guard (form nextCtx afterCall).2.isEmpty
#guard check nextCtx (form nextCtx afterCall).1 "empty" == none
#guard check (ctx false true) (removal (ctx false true)) "empty" == none
#guard check (ctx false false) (removal (ctx false false)) "empty" == some "REF-2"

end Probe.LaunchWindows

namespace Probe.LaunchValues
open Kernel Kernel.MemberEntry

example (m : Machine SourcePt) (on : m.record = true) (pt : SourcePt)
    (old latest : Place) (ne : old ≠ latest) :
    let es := [(pt, [("r",Held.ref old), ("r",Held.ref latest)]), (pt, [("r",Held.ref old)])]
    let t := (startMembers m [3] [1] 0 [] {} 0 es).1.trace
    let r := Root.binding ([1] ++ [(m.counts [1]).started],0) "r"
    (∃ i, lastBind t r = some (i,[latest],(Held.ref latest).support)) ∧
    ¬ ∃ i, lastBind t r = some (i,[old],(Held.ref old).support) := by
  intro es t r
  have bound := batchLast m [3] [1] 0 [] {} 0 es on 0 pt [("r",.ref old)] "r" (.ref latest)
    [] [latest] rfl rfl (by simp)
  refine ⟨bound, ?_⟩
  rintro ⟨i, wrong⟩
  obtain ⟨j, right⟩ := bound
  exact ne (by simpa using (congrArg (fun a => a.2.1) (Option.some.inj (wrong.symm.trans right))))

example {R : Reader} {w : Witness R} {src : SourceProgram} {code : Started SiteCode}
    {env : Env} {ms : Nat → Machine SourcePt} {j i bound : Nat} {root : Root} {ts : List Place}
    {v : Held} {t : History} {e : Event} {c ctx : Ctx R.BodyTy} {a mid b : AState R.BodyTy}
    {x : RPlace R.BodyTy} {ty : R.BodyTy} {xl : Loc R.BodyTy} {h : Holder R.BodyTy}
    {change : WindowChange} {s : Store} {act : ActId} {val : Valuation} {tests}
    (path : Trail w src code env ms j root ts v i bound h t a)
    (steps : RowEditEvents.Steps c a b tests)
    (action : ActionMatches w src code env ms j t.size e c a b h tests root ts v.support)
    (operation : WindowAt w src code env ms j ts v.support t.size e ctx mid x ty change xl val s act)
    (ok : h.invalid = none) (mem : h ∈ b.holders) :
    Selected root ts v.support i (t.push e) ∧ tests ≠ [] ∧
      ∃ l ∈ h.targets, locHolds ctx.tc val s act l ts v.support.base = true ∧
        windowBounds mid xl l ≠ [] ∧ ∀ q ∈ windowBounds mid xl l, ctx.after q = true := by
  have prev := (path.selection ok (steps.survive ok mem).1).1
  obtain ⟨kept, tested, _, bounds⟩ := rangeAtWindow prev steps action operation ok mem
  exact ⟨kept, tested, bounds⟩

end Probe.LaunchValues

namespace Probe.LaunchValues
open Kernel Kernel.MemberEntry Kernel.CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

example (L : MemberLaunch code env ms p j st g es cs q y k)
    (copies : ∀ i cl, cs[i]? = some cl →
      (ms (j+1)).store.root? (copyPlace (y,0) i).root = cl.initialCopy)
    (place : Place) (c : CellPlaces) (dst : Place)
    (first : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers place) = some (c,dst)) :
    ∃ i cl, cs[i]? = some cl ∧ c = cl.places ∧ dst = copyPlace (y,0) i ∧
      (ms (j+1)).store.root? dst.root = cl.family.initialCopy :=
  copyHit L copies place c dst first

example (L : MemberLaunch code env ms p j st g es cs q y k) (place : Place)
    (miss : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers place) = none)
    (live : (ms j).store.rootExists (st.reached place).root = true) :
    ∃ child, (ms (j+1)).strand? y = some child ∧ child.reached place = st.reached place ∧
      (ms (j+1)).store.get? (child.reached place) = (ms j).store.get? (st.reached place) :=
  copyMiss L place miss live

end Probe.LaunchValues

namespace Probe.LaunchValues
open Kernel Kernel.MemberEntry Kernel.CallProof

/-- From the member's start, keep the suffix and both a projected copy
lookup and permission for every enclosing member on that same path. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
    {permits : HostPermits} (w : Witness R) (accepts : R.Accepts src)
    (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun u =>
      ¬ Race u.trace ∧ StorePlain u.store ∧ StoredHandlesLive u ∧ HandlesCountedIn u) m)
    (birth : MemberStart (R.started src start received) env m y k b)
    (inputs : ∀ ms p j, ∀ run : RunTo (R.started src start received) env ms p,
      ms p = m → ms (j+1) = b → ∀ st g es cs q,
      ∀ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
      LaunchInputs w src start received run L) :
    ∃ ms p j, ∃ run : RunTo (R.started src start received) env ms p,
      ms p = m ∧ ms (j+1) = b ∧
      (∀ z l, (z,l) ∈ b.members → l.taken = true → z <+: y →
        (viewsAt (R.started src start received) (R.views src) m l.origin l.site).permits
          (R.judges src) = true) ∧
      ∃ st g es cs q, ∃ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
        BirthValues w src start received run L ∧
        ∀ i cl, cs[i]? = some cl → b.store.root? (copyPlace (y,0) i).root = cl.family.initialCopy := by
  obtain ⟨ms,p,j,run,last,post,layers,st,g,es,cs,q,L,batch,values,copies⟩ :=
    sourceValues w accepts base names (received := received) past birth inputs
  refine ⟨ms,p,j,run,last,post,?_,st,g,es,cs,q,L,values,copies⟩
  intro z l mem tk below
  rw [← post] at mem
  obtain ⟨_,_,_,_,_,_,_,_,_,permission,view,_⟩ := layers z l mem tk below
  rw [← last, view]
  exact permission

end Probe.LaunchValues

namespace Probe.LaunchValues
open Kernel Kernel.MemberEntry

/-- Equal records still consume distinct source captures. -/
example (act : ActId) (p : Place) :
    let b : RefCapture Nat := ⟨"r", [], none, []⟩
    let e := RowEvent.refBind (.binding act "r") [p] (Held.ref p).support
    captureSlot act [b,b] [e,e] 1 = 1 := by
  intro b e
  simp [captureSlot, b, e]

/-- A matched direct removal excludes survival even if the ordinary
event tests found no elements or keys to invalidate. -/
example {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a b : AState Ty} {h : Holder Ty}
    {x : RPlace Ty} {w : Ty} {xl : Loc Ty} {tests : List (InvEv (Loc Ty) String)}
    (transfer : WindowTransfer c a b tests h x w .removes xl)
    (direct : c.body.rowCalls.contains c.node = true)
    (ok : h.invalid = none) (mem : h ∈ b.holders) : False :=
  transfer.noDirect direct ok mem

end Probe.LaunchValues

namespace Probe.LaunchValues
open Kernel Kernel.MemberEntry

/-- Equal targets alone cannot justify changing the source root.
The last link must be a launch after the earlier preparation. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {root r : Root} {x : String} {v : Held} {ts : List Place} {i bound n : Nat}
    (chain : Copies code env ms root x v ts i bound n r) (other : r ≠ root) :
    ∃ y d, r = .binding (y,0) x ∧ lastBind (ms n).trace r = some (d, ts, v.support) ∧
      ∃ j st g fromN fromRoot, j < n ∧ ReadAt code env ms j st g x v fromN fromRoot ∧
        Copies code env ms root x v ts i bound fromN fromRoot := by
  cases chain with
  | original => exact (other rfl).elim
  | copy _ earlier _ _ read source _ _ current =>
    exact ⟨_,_,rfl,current,_,_,_,_,_,earlier,read,source⟩
  | ordered _ _ _ earlier _ frame _ _ read source _ _ _ current =>
    subst frame
    exact ⟨_,_,rfl,current,_,_,_,_,_,earlier,read,source⟩

example {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty} {h : Holder Ty}
    {x : RPlace Ty} {w : Ty} {xl : Loc Ty} {change : WindowChange} :
    ¬ WindowTransfer c a a [] h x w change xl :=
  fun transfer => transfer.nonempty rfl

end Probe.LaunchValues

namespace Probe.LaunchValues
open Kernel Kernel.MemberEntry

/-- The unmodified range argument is already bound before the loop.
The caller's storage and the entry's activation may be different. -/
example (code : Started SiteCode) (base : RunBase) (ps : List Place)
    (args : code.start.args = [("r", Held.range base ps)]) :
    let m : Machine SourcePt := Machine.start code
    let r := Root.binding code.start.act "r"
    m.store.root? r = some (.range base ps) ∧
      ∃ i, lastBind m.trace r = some (i,ps,(Held.range base ps).support) := by
  obtain ⟨store,record,_⟩ := entryArgument code [] "r" (.range base ps) [] ps args rfl (by simp)
  exact ⟨store, _, record⟩

/-- The binding follows the row, including any records made while
computing the arguments. The control must actually be a call. -/
example {code : Started SiteCode} {env : Env} {m n : Machine SourcePt}
    {s : StrandId} {st : Strand SourcePt} {fr : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {dests : List Place}
    {base : RunBase} {ps : List Place}
    (step : stepBy code env m s = some n)
    (row : DescribeProof.RanRow code m s st fr fs store events
      (.call entry [("r", .range base ps)] dests resume)) (on : m.record = true) :
    let r := Root.binding (fr.origin, (m.counts fr.origin).acts) "r"
    n.store.root? r = some (.range base ps) ∧
      ∃ i, lastBind n.trace r = some (i,ps,(Held.range base ps).support) := by
  obtain ⟨stored,record,_⟩ := callArgument step row on [] "r" (.range base ps) [] ps rfl rfl (by simp)
  exact ⟨stored, _, record⟩

end Probe.LaunchValues

namespace Probe.LaunchValues
open Kernel Kernel.MemberEntry

/-- In a function with one reference parameter, the first read can
use the entry holder directly. No forming row precedes this read.
This covers program entry, an ordinary call and a self-tail transfer. -/
example {R : Reader} {w : Witness R} {src : SourceProgram}
    {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {n f j : Nat} {entry : SourcePt} {act : ActId} {t : History} {s o : StrandId}
    {base : RunBase} {ps : List Place} {ty : R.BodyTy} {body : Body R.BodyTy}
    (site : ParameterSite code env ms n entry act [("r", .range base ps)] t s o)
    (node : w.nodeOf entry = some (f,0)) (bodyAt : (R.bodies src)[f]? = some body)
    (params : body.params = [("r",ty,.ref)]) :
    let root := Root.binding act "r"
    let v := Held.range base ps
    let h : Holder R.BodyTy := { name := "r", targets := [.path ⟨.refParam "r", []⟩] }
    Copies code env ms root "r" v ps t.size n n root ∧
      Trail w src code env ms j root ps v t.size n h (ms n).trace (entryState body) ∧
      Selected root ps v.support t.size (ms n).trace := by
  intro root v h
  have holders : (entryState body).holders = [h] := by rw [entryState, params]; rfl
  have source : Parameter w src code env ms n root v ps t.size h (entryState body) := by
    refine ⟨n,entry,act,_,t,s,o,[],[],Nat.le_refl _,site,rfl,by simp,rfl,rfl,?_,
      f,body,ty,node,bodyAt,?_,rfl,?_⟩
    · simp [bindEvents]
    · rw [params]; exact List.mem_cons_self
    · rw [holders]; rfl
  have actual := site.argument (prior := []) (rest := []) (x := "r") (v := v)
    (ts := ps) rfl rfl (by simp)
  obtain ⟨_,record,trace⟩ := actual
  simp only [bindEvents, List.filterMap_nil, Creation.append_nil] at record trace
  have path : Trail w src code env ms j root ps v t.size n h (ms n).trace (entryState body) := by
    rw [trace]
    exact .start (.inr (.inr source)) rfl rfl
  exact ⟨.original record, path, (path.selection rfl (by rw [holders]; exact List.mem_cons_self)).1⟩

end Probe.LaunchValues

namespace Probe.LaunchValues
open Kernel Kernel.MemberEntry

/-- FN-10. The replacement activation receives the subrange, even
when the old parameter selected one more element. The trailing owned
argument contributes no reference record. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {j : Nat} {s : StrandId} {st : Strand SourcePt} {fr : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {events : List RowEvent} {entry : SourcePt} {rel : List (Place × (Owned → List ObjId))}
    {base : RunBase} {head : Place} {ps : List Place} {total : Owned}
    (step : stepBy code env (ms j) s = some (ms (j+1)))
    (row : DescribeProof.RanRow code (ms j) s st fr fs store events
      (.tail entry [("bytes", .range base ps), ("total", .owned total)] rel))
    (on : (ms j).record = true) :
    let r := Root.binding (fr.origin, ((ms j).counts fr.origin).acts) "bytes"
    let t := ((ms j).afterRow st.id store events).trace
    (ms (j+1)).store.root? r = some (.range base ps) ∧
      (ms (j+1)).store.root? r ≠ some (.range base (head :: ps)) ∧
      Selected r ps (Held.range base ps).support t.size (ms (j+1)).trace := by
  intro r t
  have site := ParameterSite.tail (ms := ms) (j := j) step row on
  have actual := site.argument (prior := []) (rest := [("total", .owned total)])
    (x := "bytes") (v := .range base ps) (ts := ps) rfl rfl (by simp)
  obtain ⟨stored,_,trace⟩ := actual
  refine ⟨stored, ?_, ?_⟩
  · intro wrong
    have eq : ps = head :: ps := by simpa using stored.symm.trans wrong
    have lengths := congrArg List.length eq
    simp at lengths
  · simp [bindEvents, Held.targets] at trace
    rw [trace]
    exact formed _ _ rfl

end Probe.LaunchValues

namespace Probe.LaunchValues
open Kernel Kernel.MemberEntry Kernel.CallProof

/-- The lower bound of this child's counter and the upper bound of its
range come from the same earlier step as the saved references. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    {w : Witness R} {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (inputs : LaunchInputs w src start received run L)
    {s : SourceSite} (site : (R.code src).siteAt g.point = some s) (loop : s.form ≠ .run) :
    ∃ i parent lower upper, ∃ home : String → ActId, ∃ lo hi refs inside fn pi,
      i < j ∧ (ms i).strand? st.id = some parent ∧
      stepBy (R.started src start received) env (ms i) st.id = some (ms (i+1)) ∧
      (ms i).store.get? (parent.reached lower) = some (.owned (.int 64 false lo)) ∧
      (ms i).store.get? (parent.reached upper) = some (.owned (.int 64 false hi)) ∧
      g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
      (∀ x v, (x,v) ∈ refs → (ms i).store.get? (parent.reached (Place.binding (home x) x)) = some v) ∧
      (R.code src).base.source.fn? s.fn = some fn ∧ posInfo fn s.first = some pi ∧
      (ms (j+1)).store.root? (.binding (y,0) (loopBinder pi.stmt s.first)) =
        some (.owned (.int 64 false (lo + k.index))) ∧
      lo ≤ lo + k.index ∧ lo + k.index < hi ∧ 0 ≤ lo + k.index ∧ lo + k.index < 2^64 := by
  obtain ⟨header, fn, pi, found, info, plain, separate⟩ := inputs.loop s site loop
  obtain ⟨i, parent, lower, upper, home, lo, hi, refs, inside, lt, strand, step,
    low, high, caller, saved, bounds⟩ := header.reads
  exact ⟨i, parent, lower, upper, home, lo, hi, refs, inside, fn, pi, lt, strand, step,
    low, high, caller, saved, found, info,
    installedIteration L site found info loop caller bounds.1 bounds.2 plain separate⟩

end Probe.LaunchValues
