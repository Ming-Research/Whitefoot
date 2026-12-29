import Fixtures.ComparedCalls
import Whitefoot.DescribeProof.EntryArguments

/-! # A direct comparison at the call, then at the installed arguments

Both references select the same window. Check each observation against a
single row entry and use the caller's comparison for the pairs. -/

namespace ComparedCalls.Grow.CheckedWindow

open Kernel Probe.Calls RelProbe StateProbe DescribeProof.EntryArguments

private def val := caller.val (machine filled) frame
private def target (x : String) : Option Sel :=
  if x = "a" ∨ x = "b" then some (.one (pl "w")) else none

private def steps (ss : List RStep) : List (StepR FTy) :=
  ss.map fun s => match s with
    | .index i => .index .record (symIx i)
    | .part p => .part .record p
    | .measure "len" => .measure Layout.len
    | s => stepOf s

private theorem paths : DirectPaths caller (machine filled) frame "main" 0 (site "w" "w") (callee row)
    atCall val (fun _ => loc "w") target where
  cells := rfl
  chosenArg := by
    intro x ps arg
    obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp arg
    have mem := List.mem_of_getElem? hit
    simp [site] at mem
    subst ps
    exact List.mem_cons_self
  operand := by
    intro x u eq
    unfold target at eq
    split at eq
    · rename_i h
      cases eq
      rcases h with rfl | rfl <;>
        exact ⟨[loc "w"], .path ⟨.binding "w", []⟩, .one (pl "w"), rfl, rfl, ⟨rfl, rfl, rfl⟩, .refl _⟩
    · cases eq
  rooted := by
    intro c x ts eq
    change some (Loc.path ⟨c.root, steps c.steps⟩) = _ at eq
    exact (RPlace.mk.inj (Loc.path.inj (Option.some.inj eq))).1
  suffix := by
    intro w c q x ts l sub _ res hl
    change some (Loc.path ⟨c.root, steps c.steps⟩) = _ at res
    obtain rfl : steps c.steps = ts := (RPlace.mk.inj (Loc.path.inj (Option.some.inj res))).2
    change some (Loc.path (Ty := FTy) ⟨.binding "w", []⟩) = some l at hl
    cases hl
    cases sub with
    | read rd own mem => cases mem
    | row e mem =>
      change e ∈ row at mem
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at mem
      refine ⟨steps e.steps, ?_, rfl, ?_, ?_⟩
      · rcases mem with rfl | rfl | rfl <;> exact ⟨.inl rfl, trivial⟩
      · rcases mem with rfl | rfl | rfl <;> rfl
      · intro k
        cases k with
        | zero => exact ⟨0, rfl⟩
        | succ n =>
          refine ⟨1, ?_⟩
          rcases mem with rfl | rfl | rfl <;>
            simp only [steps, ent, List.map_cons, List.map_nil, List.take_succ_cons, List.take_nil] <;> rfl

/-- A one-entry check. No comparison of two places occurs here. -/
private def follows (a : ComparedPart) (e : Entry) : Bool :=
  let ts := steps e.steps
  let x := Sel.one (pl "w")
  decide ((a.argument = "a" ∨ a.argument = "b") ∧ StepR.deref ∉ ts ∧ e.root = a.argument ∧
    (a.writes = true → (e.cat == .writes) = true ∧ a.support = false)) &&
    a.declared.any (fun d => writtenAs d e.steps) &&
    (a.descriptor || decide (a.support = true ∧ a.place = pl "w") || (stepsHeld atCall.tc val (store filled) x ts &&
      (walkFrom atCall.tc val (store filled) (some x) ts).any fun y => y.places.any (·.covers a.place)))

private theorem any_some {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) :
    ∃ x, o = some x ∧ f x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

private theorem origin {a : ComparedPart} (h : row.any (follows a) = true) :
    StateProof.EntryApart.ArgumentOrigin (callee row) atCall val (machine filled).store target a := by
  obtain ⟨e, mem, ok⟩ := List.any_eq_true.mp h
  unfold follows at ok
  obtain ⟨left, selected⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨facts, spell⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨arg, nd, name, wr⟩ := of_decide_eq_true facts
  obtain ⟨d, decl, spelling⟩ := any_some spell
  refine ⟨.one (pl "w"), steps e.steps, e.cat == .writes, ⟨.refParam e.root, e.steps⟩,
    by rw [target, ite_eq_left arg], nd,
    List.mem_append_left _ (List.mem_map.mpr ⟨e, mem, rfl⟩), by rw [name]; rfl, wr, ?_,
    fun _ => ⟨d, e, decl, mem, name, spelling, fun hw => (wr hw).1, by rw [name]⟩⟩
  rcases Bool.or_eq_true_iff.mp selected with pre | hit
  · rcases Bool.or_eq_true_iff.mp pre with desc | base
    · exact .inl desc
    obtain ⟨support, place⟩ := of_decide_eq_true base
    rw [place]
    exact .inr (.inl ⟨support, 0, rfl, rfl⟩)
  obtain ⟨held, walk⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨y, found, inY⟩ := any_some walk
  exact .inr (.inr ⟨y, .inl ⟨held, found⟩, List.any_eq_true.mp inY⟩)

private theorem observations :
    ∃ ps, comparisonParts (setting reads) (signature reads) (machine filled).store (roots reads) = some ps ∧
      ∀ a ∈ ps, StateProof.EntryApart.ArgumentOrigin (callee row) atCall val (machine filled).store target a := by
  have check : (comparisonParts (setting reads) (signature reads) (machine filled).store (roots reads)).any
      (fun ps => ps.all fun a => row.any (follows a)) = true := by decide +kernel
  obtain ⟨ps, eq, each⟩ := any_some check
  exact ⟨ps, eq, fun a ha => origin (List.all_eq_true.mp each a ha)⟩

private theorem at_caller :
    comparedApart (setting reads) (signature reads) (machine filled).store (roots reads) = true :=
  direct_apart (σ := setting reads) (sig := signature reads) (params := roots reads)
    (m := machine filled) apart paths observations

theorem direct_entry : comparedApart (setting reads) (signature reads) arrival.entry
    (entryFrame (setting reads) (signature reads) arrival).roots = true := by
  have result := at_caller
  unfold comparedApart at result ⊢
  rw [← installed_comparison]
  exact result

end ComparedCalls.Grow.CheckedWindow
