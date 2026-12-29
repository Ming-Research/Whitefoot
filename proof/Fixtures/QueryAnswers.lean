import Fixtures.ArrivalValues
import Whitefoot.QueryAnswers

/-! # The page tag lost in translation and the base lost at a fixed length -/

namespace Kernel.ArrivalValues.PageProbe

def cells : TypeCells String :=
  { OwnFixture.cells with pageSize := fun t => if t == "small" then 2 else 4 }

def setting : StateSetting :=
  { StateCounter.cx with
    hasMeasure := fun _ m => m == MeasureCell.pageCount.name
    measureFacts := fun _ m _ y => if m == "len" then [.cmp .eq y (.lit 64 false 3)] else [] }

def state : State setting :=
  { names := [("i", "i"), ("xs", "xs")], roots := [("i", "iv"), ("xs", "xv")],
    nodes := [⟨"iv", .ver .base, RelProbe.u64⟩, ⟨"xv", .ver .base, RelProbe.T.wordStorage⟩] }

def base : RPlace String := ⟨.binding "xs", []⟩
def page : RPlace String := ⟨.binding "xs", [.page "small" 0]⟩
def body : Body String :=
  { locals := [("xs", "small", .own), ("i", "u64", .own), ("r", "range", .ref)],
    syms := [(0, "i")], nodes := [{ evs := [.formRef "r" page], succ := [], back := none, counted := none }] }

def question (tag : String) := Query.ltPageCount tag 0 base
def contents : Store :=
  { roots := [(.binding a "xs", .owned (OwnFixture.storage 3 3 0 [some (OwnFixture.u 0),
      some (OwnFixture.u 0), some (OwnFixture.u 0)])), (.binding a "i", .owned (OwnFixture.u 1))] }

def offset : Valuation := fun _ => 1

example : PageStep body 0 "small" 0 := ⟨_, _, page, rfl, rfl, by simp [Ev.places], by simp [page]⟩

theorem wrongTag : ¬ PageStep body 0 "large" 0 := by
  rintro ⟨node, e, p, hn, he, hp, step⟩
  simp [body] at hn
  subst node
  simp at he
  subst e
  simp [Ev.places] at hp
  subst p
  simp [page] at step

example (sites : Sites cells body 0 state) : ¬ sites.listed (question "large") :=
  fun h => wrongTag h.2.2

example : OffsetReads body 0 a contents offset := by
  intro node e hn he n occurs y hy
  simp [body] at hn
  subst node
  simp at he
  subst e
  simp [body, List.find?] at hy
  subst y
  exact ⟨64, false, rfl⟩

example : ¬ OffsetReads body 0 a {} offset := by
  intro reads
  obtain ⟨_, _, h⟩ := reads _ _ rfl rfl 0 (by decide) (0, "i") rfl
  cases h

#guard ((question "small").toObligation body 0 state).isSome
example : (question "small").toObligation body 0 state = (question "large").toObligation body 0 state := rfl
#guard (question "small").holds cells (changeKeys offset) contents a
#guard !(question "large").holds cells (changeKeys offset) contents a

-- Even a literal length needs the base to be present for the machine test.
#guard match (Query.ltLen 0 base).toObligation body 0 state with
  | some (.entails [] (.rel (.cmp .lt (.name "i") (.lit 64 false 3)))) => true
  | _ => false

#guard (Query.ltLen 0 base).holds cells offset contents a
#guard !(Query.ltLen 0 base).holds cells offset { roots := [(.binding a "i", .owned (OwnFixture.u 1))] } a
#guard !(Query.ltLen 0 base).holds cells (fun _ => 3) contents a
#guard (Query.leLen 0 base).holds cells (fun _ => 3) contents a

#print axioms Kernel.ArrivalValues.PrefixReads.withRows
end Kernel.ArrivalValues.PageProbe
