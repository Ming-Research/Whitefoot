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

-- Replace only the held list and its pass in a captured call.
-- The same frame, source, offset, actual destination and control are preserved.
theorem replaceBase {R : Reader} {src : SourceProgram} {f : Frame SourcePt}
    {fn : HostFn} {dest : Place} {ps : List Place} {q : SourcePt}
    (c : CapturedHost R src f fn [] dest ps q)
    (one : c.target.params = [("dest", .rangeRef)])
    (writes : c.writes = ["dest"])
    (whole : ∃ x, c.original = Place.binding f.act x)
    (raw : ps = [c.member.place f.act slot]) :
    ∃ d : CapturedHost R src f fn [] dest ps q,
      d.offset = c.offset ∧ d.expr = c.expr ∧ d.target = c.target ∧ d.member = c.member ∧
      d.original = c.original ∧
      ((∀ v ∈ d.held, ∀ r : Root, rangeHeldOk (r,v) = true) → False) := by
  let d : CapturedHost R src f fn [] dest ps q :=
    { c with
      held := [h b]
      bound := [("dest", h b)]
      pass := by rw [one]; rfl
      result := .inl whole
      owned := rfl
      places := by rw [one, writes]; exact raw.symm }
  refine ⟨d,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro shape
  have bad : false = true := shape (h b) List.mem_cons_self a.root
  cases bad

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

#print axioms replaceBase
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

-- One executed row, both bases admitted by the record.
private def cap (base : Place) : CapturedHost (reader code) program f "fill" [] answer [slot] (w.next resume) where
  member := w
  caller := fn
  info := ((posInfo fn [0]).get (by rfl))
  stmt := stmt
  expr := .node "expr" [call]
  target := fill
  trees := [atom]
  writes := ["dest"]
  held := [h base]
  bound := [("dest",h base)]
  original := answer
  next := resume
  offset := 0
  role := rfl
  function := rfl
  position := rfl
  carried := .inl rfl
  site := .alone (rest := []) rfl rfl
  instanceAt := rfl
  token := ⟨ck,⟨.lower,"fill",0,0⟩,rfl,rfl,rfl⟩
  found := rfl
  kind := rfl
  waits := rfl
  pass := rfl
  result := .inl ⟨_,rfl⟩
  owned := rfl
  place := rfl
  places := rfl
  resume := rfl

example : (cap a).held ≠ (cap b).held := by decide +kernel
example (P : Prop) : (∀ v ∈ (cap b).held, ∀ r : Root, rangeHeldOk (r,v) = true) → P := by
  intro ok
  have no : false = true := ok (h b) List.mem_cons_self a.root
  cases no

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

-- Even the update disjunct is independent of its actual place and old value.
example (p : Place) (v : Owned) : HostSource.Result prm code.source "main" own update
    change [first] p [.owned v] :=
  .inr ⟨up,first,.owned v,[],rfl,rfl,rfl,rfl,rfl⟩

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
