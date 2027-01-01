import Fixtures.ElementCells
import Whitefoot.ConcurrencyProof.VariedParts
import Whitefoot.Rows

/-! # Select the old value and the write target through the same reference -/

namespace Probe.CellSelection

open Kernel Kernel.Varied Probe.ElementCells

def a : ActId := ([], 0)
def root := v a "h"
def ref := v a "r"
def offset := v a "k"
def key := v a "keys"
def element := below root [1]
def xs : List (Place × Held) := [(ref, .ref root [key]), (offset, .owned (u8 1))]

def base : Store := { acts := [a], roots := [(ref.root, .ref root [key]),
  (offset.root, .owned (u8 1)), (root.root, .owned (arr [3, 5]))] }
def varied := (base.put element (some (.owned (u8 9)))).getD base

def select {P : Type} (k : KeyedPlace → Row P) : Row P :=
  .read ref fun h => match h with
  | .ref p ks => .read offset fun x => match x with
    | .owned (.int _ _ i) => k ((⟨p, ks⟩ : KeyedPlace).below [i.toNat])
    | _ => .outside "expected index"
  | _ => .outside "expected array reference"

def found : KeyedPlace := ⟨element, [key]⟩

theorem prefix_run {P : Type} (k : KeyedPlace → Row P) (s : Store) (ok : Known {} xs s)
    (acc : List RowEvent) :
    execRow {} (select k) s acc = execRow {} (k found) s
      (acc ++ xs.map fun x => .access { kind := .read, place := x.1 } none) := by
  obtain ⟨live, read⟩ := ok (ref, .ref root [key]) List.mem_cons_self
  obtain ⟨live', read'⟩ := ok (offset, .owned (u8 1)) (by simp [xs])
  change ({ kind := .read, place := ref } : Access).defined s [] = true at live
  change s.get? ref = _ at read
  change ({ kind := .read, place := offset } : Access).defined s [] = true at live'
  change s.get? offset = _ at read'
  have redir (p : Place) : p.redirectBy ({} : StrandReach).redirect = p := rfl
  simp only [select, execRow, redir, live, read, live', read', List.append_assoc]
  rfl

def finalRow (old : Owned) (first last : KeyedPlace) : Row (Held × Held) :=
  .write last.place (.owned (add old (u8 2))) (.finish (.goto (first.borrowed, last.borrowed)))

def getOld (first : KeyedPlace) : Row (Held × Held) :=
  .read first.place fun value => match value with
  | .owned old => select (finalRow old first)
  | _ => .outside "expected old value"

def events : List RowEvent :=
  let reads := xs.map fun x => RowEvent.access { kind := .read, place := x.1 } none
  reads ++ [.access { kind := .read, place := element } none] ++ reads ++
    [.access { kind := .write, place := element } none]

def result (s : Store) (z : Int) : RowResult (Held × Held) :=
  .ok ((s.put element (some (.owned (u8 z)))).getD s) events
    (.goto (.ref element [key], .ref element [key]))

theorem known : Known {} xs base := by
  intro x hx
  simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem apart : ∀ x ∈ xs, Separate (· = element) x.1 := by
  intro x hx
  simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> rintro _ rfl <;> rfl

theorem selected : execRow {} (select getOld) base [] = result base 7 ∧
    execRow {} (select getOld) varied [] = result varied 11 := by
  have h : Outside (· = element) base varied :=
    Outside.changed (p := element) (w := some (.owned (u8 9))) rfl rfl
  obtain ⟨left, right⟩ := h.select apart known (prefix_run getOld) []
  rw [left, right]
  let acc := (xs.map fun x => RowEvent.access { kind := .read, place := x.1 } none) ++
    [.access { kind := .read, place := element } none]
  unfold getOld
  simp only [execRow]
  change execRow {} (select (finalRow (u8 5) found)) base acc = _ ∧
    execRow {} (select (finalRow (u8 9) found)) varied acc = _
  rw [(h.select apart known (prefix_run (finalRow (u8 5) found)) acc).1,
    (h.select apart known (prefix_run (finalRow (u8 9) found)) acc).2]
  simp only [finalRow, execRow]
  exact ⟨rfl, rfl⟩

example : ¬ Known {} xs (base.setRoot offset.root (some (.owned (u8 0)))) := by
  intro h
  have wrong := (h (offset, .owned (u8 1)) (by simp [xs])).2
  change some (Held.owned (u8 0)) = some (.owned (u8 1)) at wrong
  cases wrong

example (p : Place) (W : Place → Prop) (dependent : W p) : ¬ Separate W p := by
  intro free
  have h := free p dependent
  simp [Place.overlaps, ov_covers_refl] at h

end Probe.CellSelection
