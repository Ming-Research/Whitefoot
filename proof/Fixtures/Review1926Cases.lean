import Whitefoot.ConstructionReading
import Fixtures.TypingLimits
import Fixtures.KeySelections
import Fixtures.FirstCaseTyped

namespace Review1926.Cases
open Kernel hiding Cell
open Probe.TypedRows

-- A synthetic dispatch with a nonempty key after a potentially failing index.
private def items : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes [
      "fn main() -> result: u64 pure {",
      "  let maps = 1_u8;",
      "  let names = 2_u8;",
      "  match maps^[0_u64][&names[0_u64..1_u64]] {",
      "    else => { }",
      "  }",
      "  return 0_u64;",
      "}"]))
private def code : SiteCode :=
  ⟨{ source := readSource (.node "program" (CTree.toTreeList items))
     params := { prm with
       subscript := Fixture.params.subscript
       key := fun _ s => match s.kids with
         | [_, .node "atom" [.node "borrow_expr" _], _] => some .bytes
         | _ => none } }, []⟩
private def a : ActId := ([],0)
private def pt : SourcePt := {fn := "main",pos := [2]}
private def mapP := Place.binding a "map"
private def srcTape : Tape Cell := [some (.run false), some .keyByte, some (.value .byte)]
private def walk := operandWalk types cells code pt
private def sites := Walk.sites walk srcTape
private def ret (v : Option Place × Held) : Row SourcePt := .finish (.tail pt [("v",v.2)] [])
private def row := sourceOperand code pt a ret
private def store (maps : List Place) (v : Owned) : Store :=
  let s : Store := {acts := [a]}
  let s := s.setRoot (Place.binding a (binderName "maps" [0])).root (some (.range mapP.run maps))
  let s := s.setRoot (Place.binding a (binderName "names" [1])).root (some (.owned (OwnFixture.storage 1 1 0 [some v])))
  s.setRoot mapP.root (some (.owned (.emptyMap 0)))
private def good := Owned.int 8 false 97
private def bad := Owned.int 64 false 97
private def inputs (s : Store) := row.keyInputs {} s
private def widths (s : Store) :=
  (KeySite.formations pt a ((inputs s).map Prod.snd) sites []).map (·.2.places.length)

example : TypedRowEnds types cells code pt a srcTape :=
  typedRowsEnd _ _ _ _ _ _ _ ⟨word_fits,truth_fits,(sound code.base.source).operation,(sound code.base.source).outcome⟩ (Probe.TypingLimits.real_tables _)
#guard match Walk.run walk srcTape with
  | .ok (.value .byte, []) => true
  | _ => false
#guard match execRow {} row (store [] bad) [] with
  | .stuck why => why == "a subscript past the elements of a range reference"
  | _ => false
#guard widths (store [] bad) == [1]
#guard (inputs (store [] bad)).length == 1
#guard match execRow {} row (store [mapP] bad) [] with
  | .stuck why => why == "a key element must be a byte" && stuckOwner why == some .typing
  | _ => false
#guard widths (store [mapP] bad) == [1]
#guard (inputs (store [mapP] bad)).length == 2
#guard (inputs (store [mapP] good)).length >= 2

-- A width of zero would allow the next byte-typed tape slot to be used
-- for the key. The expansion forbids it, even after an earlier bounds stop.
private def flat : Tape Cell := [some (.run false), some (.value .byte)]
example : expandBlocks srcTape [0] = some flat := rfl
theorem stoppedWidth : ¬ KeyExpansion pt a sites (inputs (store [] bad)) srcTape flat [0] := by
  intro h
  have one : widths (store [] bad) = [1] := by kernel_rfl
  have mem : 1 ∈ widths (store [] bad) := by rw [one]; simp
  obtain ⟨⟨n,b⟩,inList,length⟩ := List.mem_map.mp mem
  have e := h.reached n b inList
  change b.places.length = 1 at length
  rw [length] at e
  cases ix : b.ordinal <;> simp [ix] at e

-- The first bad byte fails the answer premise.
example : ¬ RowAnswers cells {} row srcTape (store [mapP] bad) := by
  intro h
  have g := RowProgress.acceptsRow h
  have vals : ((inputs (store [mapP] bad)).map Prod.snd) =
      [.range mapP.run [mapP], .owned bad] := by kernel_rfl
  change RowProgress.Accepts cells srcTape ((inputs (store [mapP] bad)).map Prod.snd) at g
  rw [vals] at g
  cases g.2.1

-- Production row inputs have no key classification yet.
example (b : ReadProgram.Built) (o : ReadProgram.Outer) (sel : ReadProgram.Selected) (s : Tree) :
    (ReadProgram.rowInputs b o sel).key b.source s = none := rfl
end Review1926.Cases

namespace Review1926.Cases
open Kernel hiding Cell
open Probe.TypedRows

-- The forced (but never read) extra byte does not make the premises impossible.
theorem stoppedOK :
    KeyExpansion pt a sites (inputs (store [] bad)) srcTape srcTape [1] ∧
    RowAnswers cells {} row srcTape (store [] bad) := by
  refine ⟨⟨rfl,?_⟩,?_⟩
  · let found := KeySite.formations pt a ((inputs (store [] bad)).map Prod.snd) sites []
    let summary := fun x : Nat × KeyFormation => (x.2.ordinal,x.2.places.length)
    have one : found.map summary = [(0,1)] := by kernel_rfl
    intro n b h
    have mem : summary (n,b) ∈ found.map summary := List.mem_map_of_mem h
    rw [one,List.mem_singleton] at mem
    change (b.ordinal,b.places.length) = (0,1) at mem
    rw [(Prod.mk.inj mem).1,(Prod.mk.inj mem).2]
    rfl
  · intro h _ got
    have e : some (Held.range mapP.run []) = some h := got
    cases e
    exact ⟨⟨rfl,rfl⟩,trivial⟩
end Review1926.Cases
