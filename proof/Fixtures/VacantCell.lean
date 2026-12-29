import Fixtures.ElementCells
import Whitefoot.ConcurrencyProof.PartRuns

/-! # Vary an untouched vacant slot while another element is incremented -/

namespace Probe.VacantCell

open Kernel Kernel.Varied Probe.ElementCells

def byte (v : Owned) : Prop := ∃ n : Nat, n < 256 ∧ v = u8 n

theorem sum (i j : Nat) : add (u8 i) (u8 j) = u8 ((i + j) % 256 : Nat) := by
  simp [add, onCodes, u8]

theorem law : Family.Lawful byte (.op (u8 0) add) := by
  refine ⟨⟨0, by decide, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨i, _, rfl⟩ ⟨j, _, rfl⟩
    exact ⟨_, Nat.mod_lt _ (by decide), sum i j⟩
  · rintro _ _ _ ⟨i, _, rfl⟩ ⟨j, _, rfl⟩ ⟨k, _, rfl⟩
    change add (add (u8 i) (u8 j)) (u8 k) = add (u8 i) (add (u8 j) (u8 k))
    simp only [sum, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  · rintro _ _ ⟨i, _, rfl⟩ ⟨j, _, rfl⟩
    exact (sum i j).trans ((by rw [Nat.add_comm] : u8 ((i + j) % 256 : Nat) = u8 ((j + i) % 256 : Nat)).trans (sum j i).symm)
  · rintro _ ⟨i, hi, rfl⟩
    exact (sum 0 i).trans (by rw [Nat.zero_add, Nat.mod_eq_of_lt hi])

def script := histogram (slots [some (u8 5), none, some (u8 7)]) [(0, 1), (2, 2), (2, 4)]
def env : Env := ({} : Env).inOrder
def h := v ([], 0) "h"
def middle : CellPart := ⟨0, [1, 0], below h [1], .op (u8 0) add⟩

example : middle.In [elems (.op (u8 0) add) (a := ([], 0))] :=
  ⟨elems (.op (u8 0) add) (a := ([], 0)), rfl, rfl, rfl, 1, rfl, rfl, rfl⟩

-- First iteration with its argument bindings and the caller underneath.
def act : ActId := ([0], 0)
def caller : Frame Pt := { point := (0, 2), act := ([], 0), origin := [] }
def member : Strand Pt := { id := [], frames := [
  { point := (1, 0), act, origin := [0] }, caller] }
def launch : Machine Pt := { strands := [member], store := {
  acts := [act, ([], 0)], roots := [
    ((v act "x").root, .owned (u8 1)), ((v act "k").root, .owned (u8 0)),
    ((v act "h").root, .ref h []), (h.root, .owned (slots [some (u8 5), none, some (u8 7)]))] } }

def init : Option Bool → Machine Pt
  | none => launch
  | some b => { launch with store := (launch.store.put middle.cell
      (some (.owned (u8 (if b then 9 else 4))))).getD launch.store }

def target := below h [0]
def readEvent (p : Place) : RowEvent := .access {kind := .read, place := p} none
def events := [readEvent (v act "h"), readEvent (v act "k"), readEvent (v act "x"),
  readEvent target, RowEvent.access {kind := .write, place := target} none]
def written (i : Option Bool) :=
  ((init i).store.put target (some (.owned (u8 6)))).getD (init i).store

theorem row (i : Option Bool) :
    execRow {} (Code.rowAt script (1, 0) act) (init i).store [] =
      .ok (written i) events (.ret []) := by
  change execRow {} (through act "h" fun p => index (v act "k") fun k =>
    .read (v act "x") fun x => match x with
    | .owned x => ElementCells.change (below p [k]) (add · x) done
    | _ => .outside "not a value") (init i).store [] = _
  have read (p : Place) (x : Held) (live : ({kind := .read, place := p} : Access).defined (init i).store [] = true)
      (val : (init i).store.get? p = some x) (k : Held → Row Pt) (acc : List RowEvent) :
      execRow {} (.read p k) (init i).store acc =
      execRow {} (k x) (init i).store (acc ++ [readEvent p]) := by
    rw [execRow]
    have redir : p.redirectBy ({} : StrandReach).redirect = p := rfl
    simp only [redir, live, val, readEvent]
  have hr := read (v act "h") (.ref h []) (by rcases i with _ | (_ | _) <;> rfl)
    (by rcases i with _ | (_ | _) <;> rfl)
  have kr := read (v act "k") (.owned (u8 0)) (by rcases i with _ | (_ | _) <;> rfl)
    (by rcases i with _ | (_ | _) <;> rfl)
  have xr := read (v act "x") (.owned (u8 1)) (by rcases i with _ | (_ | _) <;> rfl)
    (by rcases i with _ | (_ | _) <;> rfl)
  have old := read (below h [(0 : Int).toNat]) (.owned (u8 5)) (by rcases i with _ | (_ | _) <;> rfl)
    (by rcases i with _ | (_ | _) <;> rfl)
  simp only [through, hr, index, kr, u8, xr, ElementCells.change, old, done]
  rw [execRow]
  rcases i with _ | (_ | _) <;> rfl

def moved (i : Option Bool) := (({ init i with store := written i } : Machine Pt).emit []
  (events.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses events)

def out (i : Option Bool) : Machine Pt :=
  (((moved i).emit [] (activationEnd (moved i) act)).dropActivation act).setStrand
    {member with steps := 1, frames := [caller]}

theorem raw_step (i : Option Bool) : stepStrand script env (init i) [] = .next (out i) [] := by
  have go : stepStrand script env (init i) [] = rowStep script env (init i) {member with steps := 1} := by
    rcases i with _ | (_ | _) <;> rfl
  rw [go]
  simp only [rowStep, member, Strand.reach, List.isEmpty, ↓reduceIte, row]
  rcases i with _ | (_ | _) <;> rfl

example : launch.store.placeExists middle.cell = true ∧ launch.store.get? middle.cell = none :=
  ⟨rfl, rfl⟩

example (b : Bool) : launch.store.put middle.cell (some (.owned (u8 (if b then 9 else 4)))) =
    some (init (some b)).store := by cases b <;> rfl

example : ¬ Shared byte middle.family (fun i => (init i).store.get? middle.cell)
    (fun i => (out i).store.get? middle.cell) := by
  rintro ⟨_, _, all⟩
  obtain ⟨_, _, old, _⟩ := all none
  change none = some _ at old
  contradiction

def inside (m : Machine Pt) : Prop := 1 < ((m.strand? []).map fun st => st.frames.length).getD 0

theorem compared : Progress (orderedAt middle byte) some none init out := by
  have typed : ∀ x, (orderedAt middle byte).listed x → ∀ j : Bool,
      x.family.Starts byte ((init (some j)).store.get? x.cell) := by
    rintro _ rfl j
    cases j
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨9, by decide, rfl⟩
  have raw : ∀ i, stepStrand script env (init i) [] = .next (out i) [] := raw_step
  have same : ∀ i, out i = { out none with store := (out i).store } := by
    rintro (_ | (_ | _)) <;> rfl
  have moves : ∀ x, (orderedAt middle byte).listed x →
      Change byte x.family (fun i => (init i).store.get? x.cell) (fun i => (out i).store.get? x.cell) := by
    rintro _ rfl
    have eq : (fun i => (out i).store.get? middle.cell) = (fun i => (init i).store.get? middle.cell) := by
      funext i
      rcases i with _ | (_ | _) <;> rfl
    rw [eq]
    exact .same
  refine (single (c := script) (env := env) (s := []) (inside := inside)
    (D := orderedAt middle byte) (idx := some) (base := none) (start := init) (n := out)
    (by rintro _ rfl; exact law) typed ?_ ?_ ?_ ?_ raw same ?_ moves false rfl).2
  · intro x y eq onX
    unfold inside Machine.strand? at *
    rwa [eq]
  · exact Nat.lt_succ_self 1
  · rintro (_ | (_ | _)) <;> rfl
  · intro st o hd seen next stAt
    change some member = some st at stAt
    cases stAt
    intro mode
    cases mode
  · exact Nat.lt_irrefl 1

example : middle.family.Leaves byte (some (.owned (u8 4))) (some (.owned (u8 9)))
    ((out (some false)).store.get? middle.cell) ((out (some true)).store.get? middle.cell) :=
  compared.leaves middle rfl false true

example (i : Option Bool) : (out i).store.get? middle.cell = (init i).store.get? middle.cell :=
  congrFun (compared.empty middle rfl _ _ rfl rfl) i

example (i : Option Bool) : (out i).store.get? (below h [0]) = some (.owned (u8 6)) ∧
    (out i).store.get? (below h [2]) = some (.owned (u8 7)) ∧ ¬ inside (out i) := by
  rcases i with _ | (_ | _) <;> exact ⟨rfl, rfl, Nat.lt_irrefl 1⟩

end Probe.VacantCell
