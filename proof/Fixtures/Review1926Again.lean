import Fixtures.ConstructionTables
import Fixtures.DescriptorPrograms.Programs
import Fixtures.KeySelections
import Fixtures.TypingLimits
import Whitefoot.CodeProgress

namespace Review1926Again
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures Probe.GenericConstructions
local instance : DecidableEq Ty := Ty.decEq

def wrapped := bundle "struct Parcel<A: copy> {\n  content: A;\n}\n\nfn packit<T: copy>(x: T) -> result: Parcel<T> pure {\n  return Parcel<T>(content: x);\n}\n\nfn main() -> result: unit pure {\n  let a = packit::<u16>(x: 1_u16);\n  let b = packit::<u32>(x: 1_u32);\n  return unit;\n}\n"
#guard typingRefusals wrapped == []
#guard typingRefusals paired == []
#guard typingRefusals (bundle (((textOf paired).replace "(1_u8)" "(x: 1_u8)").replace "(1_u64)" "(x: 1_u64)")) == []
def argsAt (b : Built) (bits : Nat) : Option (List Tree) := do
  let name := ReadRecords.instanceName ⟨.decl (bundleModuleOf wrapped) "packit", [[.head s!"u{bits}" 0]], []⟩
  let f ← b.source.fn? name
  let bt ← b.types name
  let s ← stmtAt f.body [0]
  let e ← s.own.find? (·.prod == "expr")
  let c ← e.kids.head?
  let u := Ty.int bits false
  let id := DeclId.program (bundleModuleOf wrapped) "Parcel"
  let t := Ty.named id [u] [] []
  guard (bt.expr [0] e == some (t,.own) && (pairTypes b).construction c == some t && pathOf c.kids == some [nominalName id])
  let .construction 0 ["content"] := resolveCall (rowInputs b (outerOf b) (selectedOf b)) b.source c | none
  return c.kids

def swapOther : Option Bool := do
  let b := builtOf given wrapped
  let p ← argsAt b 16
  let q ← argsAt b 32
  let t ← pairLookup b p
  let u ← pairLookup b q
  if h : pathOf p = pathOf q then
    let wrong : {v : Ty // RowTypeTables.ReadCall b q v} := ⟨t.val,transfer t.property h⟩
    return wrong.val != u.val
  else none
#guard swapOther == some true

def wrapB := builtOf given wrapped
example : RowTypeTables (pairTypes wrapB) wrapB.relationInput.cells
    (rowInputs wrapB (outerOf wrapB) (selectedOf wrapB)) wrapB.source := by
  apply RowTypeTables.actualReading
  intro ck t eq
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact a.property

open Kernel.DescriptorPrograms
def changed (sel : String) (page direct : Bool) : SourceProgram :=
  bundle (((((textOf (program sel page direct)).replace "u64, 2>" "u64, 3>").replace "value: 3_u64" "value: 2_u64").replace "..2_u64" "..3_u64").replace "capacity: 2_u64" "capacity: 5_u64" |>.replace "value: 8_u64);" "value: 8_u64);\n  place_back(window: &s.inner, value: 9_u64);")
def more := [false,true].flatMap fun direct =>
  [changed "[2_u64]" false direct, changed ".all" false direct, changed ".pages[0_u64]" true direct]
#guard more.map typingRefusals == [[],[],[],[],[],[]]
#guard more.map runs == ["2","6","2","2","6","2"]
#guard more.map equations == List.replicate 6 (some [])
#guard typedWalk ("Segments","&s^[0_u64]") == some (["ref","?"],"run")
#guard typedWalk ("Paged","&s^.pages[1_u64]") == some (["ref","u64"],"run")
#print axioms Kernel.typedRowsEnd
end Review1926Again

namespace Review1926Again
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

local instance : DecidableEq Ty := Ty.decEq
def sourceKeys := bundle "fn inspect(maps: &[ConcurrentHashMap<u8>]) -> result: unit reads(maps) {\n  let names = array_filled::<u8, 2>(value: 97_u8);\n  let x = maps^[1_u64][&names[0_u64..2_u64]];\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n"
#guard typingRefusals sourceKeys == []
def act : ActId := ([],0)
def mapP := Place.binding act "table"
def checkKeys (n : Nat) : Option (Bool × Nat × List Nat) := do
  let b := builtOf given sourceKeys
  let f ← b.source.fns.find? fun f => f.name != "main"
  let stmt ← stmtAt f.body [1]
  let e ← stmt.own.find? (·.prod == "expr")
  let [a] := e.kids | none
  let [p] := a.kids | none
  let raw := rowInputs b (outerOf b) (selectedOf b)
  let prm := {raw with key := fun _ s => match s.kids with
      | [_, .node "atom" [.node "borrow_expr" _], _] => some .bytes
      | _ => none }
  let scope := scopeAt f [1]
  let m ← scope.lookup "maps"
  let k ← scope.lookup "names"
  let s : Store := {acts := [act]}
  let s := s.setRoot (Place.binding act m).root (some (.range mapP.run ([Place.binding act "other",mapP].take n)))
  let s := s.setRoot (Place.binding act k).root (some (.owned (.fullArray [.int 8 false 97,.int 8 false 97])))
  let tape : Tape Ty := [some (.run false),some .keyByte]
  let walk := Walk.place Probe.TypeStops.types b.relationInput.cells prm b.source scope .start 60 p
  let .ok (_,[]) := Walk.run walk tape | none
  let row : Row Place := withPlace prm b.source act scope 60 p fun q => .finish (.goto q.place)
  let selected ← match execRow {} row s [] with
    | .ok _ _ (.goto q) => if q == mapP.entry [97,97] then some true else none
    | .stuck "a subscript past the elements of a range reference" => some false
    | _ => none
  let inputs := row.keyInputs {} s
  let replay := KeySite.formations {fn := f.name, pos := [1]} act (inputs.map Prod.snd) (Walk.sites walk tape) []
  return (selected, inputs.length, replay.map (·.2.places.length))

#guard checkKeys 1 == some (false,1,[])
#guard checkKeys 2 == some (true,3,[2])
end Review1926Again

namespace Review1926Again
open Kernel DescriptorTests
#guard RunSelector.extent 1 (.owned (.int 64 false (2^64-1))) (.page (2^63)) == some (2^63,2^64-1)
#guard RunSelector.extent 2 (.owned (.int 64 false (2^64-1))) (.page (2^63)) == none
#guard RunSelector.extent 0 (.owned (.int 64 false (2^64))) .all == none
def badSlot : Bool := Id.run do
  let some a := parsed "Segments" "&s^[i]" | return false
  let prm := { DescriptorTests.params with storage := fun _ => storage true }
  return (walk prm a [some .ref,w,none] |>.isSome) &&
    (walk prm a [some .ref,w,some .keyByte] |>.isNone) &&
    (walk prm a [some .ref,some .ref,none] |>.isNone)
#guard badSlot
end Review1926Again

namespace Probe.KeyPrefixes
open Kernel hiding Cell
open Probe.TypedRows

example : TypedRowEnds types cells code pt a srcTape :=
  typedRowsEnd _ _ _ _ _ _ _ ⟨word_fits,truth_fits,(sound code.base.source).operation,(sound code.base.source).outcome⟩ (Probe.TypingLimits.real_tables _)

end Probe.KeyPrefixes
