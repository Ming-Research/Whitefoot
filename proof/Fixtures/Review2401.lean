import Whitefoot.SafetyProof.HostTable
import Fixtures.HostArray
import Fixtures.HostReading
import Fixtures.HostCallViews
import Fixtures.HostComparison
import Fixtures.FirstLaunch
import Fixtures.FirstHostOperands

namespace Review2401
open Kernel Kernel.MemberEntry Kernel.SafetyControls

private def a := Place.binding ([],0) "array"
private def b := Place.binding ([],0) "other"
private def slot := a.below (Layout.slotPath 0)
private def h (base : Place) := Held.range base.run [slot] []
private def params (base : Place) : List (RootEntry rangeSetting.toRelSetting) :=
  [⟨"dest",a.root,h base,MT.ref (.run false (.int 8 false))⟩]
private def byte := MT.owned (.int 8 false)

-- Even the SAME typed, nonempty table cannot identify the base.
theorem eitherBase (base : Place) :
    HostPassed rangeSetting fillSignature [] [slot] (params base) [(slot,byte)] := by
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  rfl

#guard rangeHeldOk (a.root,h a)
#guard !rangeHeldOk (a.root,h b)

private def dest := Place.binding ([1],0) "answer"
private def child : Strand SourcePt :=
  {id := [1], member := true, frames := [], redirect := [({toPlace := a},b)]}
private def good : Store :=
  {acts := [([],0),([1],0)], roots := [(b.root,.owned (.fullArray [.int 8 false 12]))]}
private def wrong : Store :=
  {good with roots := [(a.root,.owned (.fullArray [.int 8 false 12]))]}
#guard child.reached slot == b.below (Layout.slotPath 0)
#guard !good.placeExists slot && good.placeExists (child.reached slot)
#guard wrong.placeExists slot && !wrong.placeExists (child.reached slot)

-- A live result and successful typed argument pass do not suffice.
example : ¬ HostSlots rangeSetting child (child.reached dest) byte [(slot,byte)] wrong := by
  intro ready
  have typed : typedHeld rangeSetting (.owned (.int 8 false 4)) byte = true := by decide +kernel
  have bad : false = true := (ready.2 _ typed).1.1
  cases bad

example : HostSlots rangeSetting child (child.reached dest) byte [(slot,byte),(slot,byte)] good := by
  apply HostSlots.ofOrdered
  · exact fun _ _ => ⟨rfl,rfl,rfl⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
    subst x
    exact fun _ _ => ⟨rfl,rfl,rfl⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
    subst x
    exact fun _ => Nat.zero_le _
  · simp [List.pairwise_cons]

#print axioms Edge.hostCompared
#print axioms CapturedHost.comparisonHeld
end Review2401

namespace Review2401
open Kernel Kernel.MemberEntry Kernel.SafetyControls

-- A row-level model. No assumption of accepted source, launch or reader laws.
private def atom : Tree := .node "atom" [.node "place" [.node "pbase" [wordLeaf "p"]]]
private def ck : List Tree := [.node "callee" [wordLeaf "fill"], .node "atom_list" [atom]]
private def call : Tree := .node "call" ck
private def stmt : Tree := .node "expr_stmt" [call]
private def fn : SourceFn :=
  {name := "main", params := ["p"], results := [], body := [stmt],
   refParams := ["p"], rangeParams := ["p"]}
private def fill : CallTarget :=
  {name := "fill", params := [("dest",.rangeRef)], copy := true, kind := .host "fill" ["dest"] false}
private def code : SourceCodeK :=
  { source := {aliases := [], fns := [fn]},
    params := { firstCaseParams with callee := fun _ _ => .external "fill", target := fun _ _ => some fill } }
private def w : MemberAt := ⟨"main",[0],([],0),[],["p"],[],[]⟩
private def own : ActId := ([1],0)
private def pt : SourcePt := {fn := "main", pos := [0]}
private def f : Frame SourcePt := {point := {pt with caller := some (.member w)}, act := own, origin := [1]}
private def answer := Place.binding own (hiddenName "result" [0])
private def resume := {pt with phase := 15}
private def store : Store :=
  {acts := [own,([],0)], roots := [(.binding own "p",h a),(a.root,.owned (.fullArray [.int 8 false 12]))]}
private def row := w.row own (Code.rowAt code pt own)
#guard rangesWellFormed store
#guard match execRow {} row store [] with
  | .ok t evs (.host "fill" [] false d [p] q) =>
    decide (t.get? (Place.binding own "p") = some (h a)) &&
    d == answer && p == slot && decide (q = w.next resume) &&
    decide (RowEvent.accesses evs = [{kind := .read, place := Place.binding own "p"}])
  | _ => false

private def cut : HostSource.Cut :=
  ⟨{},store,store,[.access {kind := .read, place := Place.binding own "p"} none]⟩
private def pi := (posInfo fn [0]).get (by rfl)
private theorem readArg (params : RowParams) (source : Source)
    (d : Place) :
    HostSource.Gives w own cut (HostSource.operands params source own pi.scope pi.fuel [atom]
      (.inl d) fun z => .finish (.goto z)) (d,[h a]) := by
  unfold HostSource.Gives
  simp only [HostSource.operands,withAtoms]
  rw [show pi.fuel = 16 from rfl, withAtom]
  simp only [atom,Tree.kids,withPlace,wordLeaf]
  change execRow _ (HostSource.observe _ _
    (withSteps params source own pi.scope 14 {place := Place.binding own "p"} []
      fun q => .read q.place fun v => .finish (.goto (d,[v])))) _ _ = _
  rw [withSteps]
  simp only [HostSource.observe,execRow]
  rfl

private def cap : CapturedHost (reader code) program f "fill" [] answer [slot] (w.next resume) cut where
  member := w
  caller := fn
  info := pi
  scope := pi.scope
  stmt := stmt
  expr := .node "expr" [call]
  target := fill
  trees := [atom]
  writes := ["dest"]
  held := [h a]
  bound := [("dest",h a)]
  original := answer
  next := resume
  offset := 0
  role := rfl
  function := rfl
  position := rfl
  carried := .inl ⟨rfl,rfl⟩
  site := .alone (rest := []) rfl rfl
  instanceAt := rfl
  token := ⟨ck,⟨.lower,"fill",0,0⟩,rfl,rfl,rfl⟩
  found := rfl
  kind := rfl
  waits := rfl
  pass := rfl
  result := ⟨.inl answer, ⟨_,rfl,by decide,.inl (by decide)⟩, readArg _ _ _⟩
  owned := rfl
  place := rfl
  places := rfl
  resume := rfl

theorem replaceBase {hs : List Held}
    (result : HostSource.Result code.params code.source "main" own stmt fill [atom] answer hs
      w pi.scope pi.fuel cut) : hs = cap.held := by
  obtain ⟨mode, shape, eval⟩ := result
  cases mode with
  | inl d =>
    have known : HostSource.Gives w own cut
        (HostSource.operands code.params code.source own pi.scope pi.fuel [atom]
          (.inl d) fun x => .finish (.goto x)) (d,[h a]) := readArg _ _ _
    exact (Prod.mk.inj (Control.goto.inj (RowResult.ok.inj (eval.symm.trans known)).2.2)).2
  | inr u =>
    obtain ⟨_, impossible, _⟩ := shape
    cases impossible

example : ¬ HostSource.Result code.params code.source "main" own stmt fill [atom] answer [h b]
    w pi.scope pi.fuel cut := by
  intro h
  exact (by decide +kernel : [Review2401.h b] ≠ [Review2401.h a]) (replaceBase h)

#print axioms replaceBase

end Review2401

namespace Review2401
open Kernel Kernel.MemberEntry

-- This tests only the pointwise predicate, with no reachability assertion.
private def malformed : Machine SourcePt :=
  {store := {acts := [own], roots := [(.binding own "p",h b)]}}

theorem priorAlone : (¬ Race malformed.trace ∧ Prior malformed) ∧
    rangesWellFormed malformed.store = false := by
  refine ⟨⟨(fun eq => by cases eq), ⟨?_,?_,?_⟩⟩,rfl⟩
  · intro r v hv
    obtain ⟨_,mem,eq⟩ := Option.map_eq_some_iff.mp hv
    have one := List.mem_singleton.mp (List.mem_of_find?_eq_some mem)
    rw [one] at eq
    subst v
    intro p hp
    change p ∈ [slot,b] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Place.isOpen_iff.mp (by decide +kernel)
    obtain rfl := List.mem_singleton.mp hp
    exact Place.isOpen_iff.mp (by decide +kernel)
  · intro x hx o ho
    obtain rfl := List.mem_singleton.mp hx
    cases ho
  · intro o ob eq
    cases eq

-- No written argument can compensate for a missing zero-write destination.
example : ¬ HostSlots SafetyControls.rangeSetting child (child.reached slot) byte [] wrong := by
  intro ready
  have bad : false = true := (ready (.int 8 false 4) (by decide +kernel)).1
  cases bad

end Review2401

namespace Review2401
open Kernel Kernel.MemberEntry Kernel.SafetyControls
open Probe.Calls StateProof.SuppliedComparison

private def valPlace : Tree := .node "place" [.node "pbase" [wordLeaf "x"]]
private def first : Tree := .node "atom" [wordLeaf "move", valPlace]
private def update : Tree := .node "set_stmt" [valPlace, .node "expr" [.node "call"
    [.node "callee" [wordLeaf "change"], .node "atom_list" [first]]]]
private def change : CallTarget :=
  {name := "change", params := [("old",.owned)], copy := true, kind := .host "change" [] false}
private def prm : RowParams := { firstCaseParams with
  callee := fun _ _ => .external "change"
  target := fun _ _ => some change }
private def up : TargetUpdate := ⟨change,valPlace,true,[]⟩
example : targetUpdateOf? prm code.source "main" update = some up := rfl

private def old := Owned.int 8 false 9
private def before : Store := {acts := [own], roots := [(.binding own "x",.owned old)]}
#guard match execRow {} (targetUpdateRow (fun q _ => q) prm code.source own [("x","x")] 10 up
    (some resume)) before [] with
  | .ok s _ (.host "change" [v] false d [] _) =>
    decide (v = old) && d == Place.binding own "x" && (s.get? d).isNone
  | _ => false

private def x := Place.binding own "x"
private def moved : HostSource.Cut :=
  ⟨{},before,(before.put x none).getD before,
   [.access {kind := .consume, place := x, updateTarget := true} (some (.owned old))]⟩
private def observed (p : Place) (v : Owned) :=
  HostSource.Result prm code.source "main" own update change [first] p [.owned v]
    w [("x","x")] 10 moved

private theorem stepX {P : Type} (k : KeyedPlace → Row P) :
    withPlace prm code.source own [("x","x")] 10 valPlace k = k {place := x} := by
  rw [withPlace]
  change withSteps prm code.source own [("x","x")] 9 {place := x} [] k = _
  rw [withSteps]

private theorem movedArg : HostSource.Gives w own moved
    (HostSource.operands prm code.source own [("x","x")] 10 [first]
      (.inr up) fun z => .finish (.goto z)) (x,[.owned old]) := by
  unfold HostSource.Gives
  simp only [HostSource.operands,withAtoms,takeUpdated,up,stepX,↓reduceIte,HostSource.observe,execRow]
  rfl

example : observed x old := ⟨.inr up,⟨first,rfl,rfl,rfl,rfl,rfl⟩,movedArg⟩

theorem updateOnly {p : Place} {v : Owned} (result : observed p v) : p = x ∧ v = old := by
  obtain ⟨mode, shape, eval⟩ := result
  cases mode with
  | inl d =>
    unfold HostSource.Gives at eval
    simp only [HostSource.operands,withAtoms,withAtom] at eval
    change execRow _ (HostSource.observe _ _
      (withPlace prm code.source own [("x","x")] 9 valPlace fun q =>
        .consume q.place fun h => .finish (.goto (d,[h])))) _ _ = _ at eval
    rw [withPlace] at eval
    change execRow _ (HostSource.observe _ _
      (withSteps prm code.source own [("x","x")] 8 {place := x} [] fun q =>
        .consume q.place fun h => .finish (.goto (d,[h])))) _ _ = _ at eval
    rw [withSteps] at eval
    simp only [HostSource.observe,execRow] at eval
    cases eval
  | inr u =>
    obtain ⟨_, found, _⟩ := shape
    have eq : up = u := Option.some.inj found
    subst u
    have known : HostSource.Gives w own moved
        (HostSource.operands prm code.source own [("x","x")] 10 [first]
          (.inr up) fun z => .finish (.goto z)) (x,[.owned old]) := movedArg
    have same := Control.goto.inj (RowResult.ok.inj (eval.symm.trans known)).2.2
    simpa using same

example : ¬ observed answer old := fun h => (by decide +kernel : answer ≠ x) (updateOnly h).1
example : ¬ observed x (.int 8 false 8) := fun h => (by decide +kernel : Owned.int 8 false 8 ≠ old) (updateOnly h).2

-- A nonmoving update and an ordinary read have identical access events.
private def readX : Tree := .node "atom" [valPlace]
private def replaceX : Tree := .node "set_stmt" [valPlace, .node "expr" [.node "call"
    [.node "callee" [wordLeaf "change"], .node "atom_list" [readX]]]]
private def copied : HostSource.Cut :=
  ⟨{},before,before,[.access {kind := .read, place := x} none]⟩
private def readUpdate (p : Place) :=
  HostSource.Result prm code.source "main" own replaceX change [readX] p [.owned old]
    w [("x","x")] 10 copied
private def copyUp : TargetUpdate := {up with moves := false}
private theorem copyArg : HostSource.Gives w own copied
    (HostSource.operands prm code.source own [("x","x")] 10 [readX]
      (.inr copyUp) fun z => .finish (.goto z)) (x,[.owned old]) := by
  unfold HostSource.Gives
  simp only [HostSource.operands,withAtoms,takeUpdated,copyUp,up,stepX,Bool.false_eq_true,↓reduceIte,HostSource.observe,execRow]
  rfl
example : readUpdate x := ⟨.inr copyUp,⟨readX,rfl,rfl,rfl,rfl,rfl⟩,copyArg⟩
private theorem sameRead : HostSource.Gives w own copied
    (HostSource.operands prm code.source own [("x","x")] 10 [readX]
      (.inl answer) fun z => .finish (.goto z)) (answer,[.owned old]) := by
  unfold HostSource.Gives
  simp only [HostSource.operands,withAtoms,withAtom]
  change execRow _ (HostSource.observe _ _
    (withPlace prm code.source own [("x","x")] 9 valPlace fun q =>
      .read q.place fun v => .finish (.goto (answer,[v])))) _ _ = _
  rw [withPlace]
  change execRow _ (HostSource.observe _ _
    (withSteps prm code.source own [("x","x")] 8 {place := x} [] fun q =>
      .read q.place fun v => .finish (.goto (answer,[v])))) _ _ = _
  rw [withSteps]
  simp only [HostSource.observe,execRow]
  rfl
example : ¬ readUpdate answer := by
  rintro ⟨d | u, shape, eval⟩
  · obtain ⟨_,_,_,bad | bad⟩ := shape
    · exact bad rfl
    · cases bad
  · obtain ⟨_,found,_⟩ := shape
    have eq : copyUp = u := Option.some.inj found
    subst u
    have bad := (Prod.mk.inj (Control.goto.inj (RowResult.ok.inj (eval.symm.trans copyArg)).2.2)).1
    exact (by decide +kernel : answer ≠ x) bad

private def two := bnd [refP "p", refP "q"] [ent .writes "p" [], ent .writes "q" []]
private def rev := bnd [refP "first", refP "second"] [ent .writes "second" [],ent .writes "first" []]
private def ps : List CallArg := [.ref [loc "a"],.ref [loc "b"]]
#guard agrees two rev ps
#guard (two.substRow ps).map (·.arg) == [0,1]
#guard (rev.substRow ps).map (·.arg) == [1,0]

private def wide := MT.owned (.int 64 false)
private def mixed : List (RootEntry rangeSetting.toRelSetting) :=
  [⟨"empty",b.root,.range b.run [] [],MT.ref (.run false (.int 8 false))⟩,
   ⟨"one",b.root,.ref b [],MT.ref (.one (.int 64 false))⟩] ++ params a
private def names := ["empty","dest","one","dest"]
example : hostTargets? rangeSetting mixed names = some [(slot,byte),(b,wide),(slot,byte)] := rfl
example : hostTargets? rangeSetting mixed names ≠ some [(slot,byte),(b,byte),(slot,byte)] := by
  intro eq
  have bad : (64 : Nat) = 8 := by
    change some [(slot,byte),(b,wide),(slot,byte)] = _ at eq
    cases eq
  cases bad
end Review2401

namespace Review2401
open Kernel Kernel.MemberEntry
-- Raw statement trees may contain competing right sides. The grammar
-- excludes this case, whereas a call witness alone does not.
private def rhs := Tree.node "expr" [call]
private def competing := Tree.node "let_stmt"
  [.node "propagate_let_rhs" [.node "expr" []], .node "ordinary_let_rhs" [rhs]]
example : DescribeProof.RowCall competing rhs :=
  .bound (rhs := .node "ordinary_let_rhs" [rhs]) rfl rfl rfl rfl
example : hostExpression code.params code.source pt {pi with stmt := competing} ≠ some rhs := by
  intro h
  cases h

end Review2401
