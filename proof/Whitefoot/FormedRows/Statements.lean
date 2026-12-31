module

public import Whitefoot.FormedRows.Actions

/-! # The expressions a statement selects before and after a part move -/

@[expose] public section


namespace Kernel.FormedRows

open DeliveryProof ReadRecords Ebnf

variable {fuel : Nat} {s : Tree} {pi : PosInfo} {f : SourceFn} {pos : SPos}

theorem Within.exprs {p : String} {ks : List Tree} (h : Within (fuel / 2) (.node p ks))
    (live : active p = true) : ∀ e ∈ ks.filter (·.prod == "expr"), Original fuel e := by
  intro e mem
  obtain ⟨inside, name⟩ := List.mem_filter.mp mem
  cases e with
  | leaf => cases name
  | node q js =>
    have eq : q = "expr" := eq_of_beq name
    subst q
    exact original (h.child inside live)

theorem Within.selected {p : String} {ks : List Tree} (h : Within (fuel / 2) (.node p ks))
    (live : active p = true) (need : onRhs p (needs (fun _ => false) (· == "expr")) = true) :
    ∃ e, ks.find? (·.prod == "expr") = some e ∧ Original fuel e := by
  obtain ⟨e, found⟩ := h.good.has (q := p) rfl "expr" need
  change ks.find? (·.prod == "expr") = some e at found
  have name := List.find?_some found
  exact ⟨e, found, h.exprs live e (List.mem_filter.mpr
    ⟨List.mem_of_find?_eq_some found, name⟩)⟩

theorem Within.counted {ks : List Tree} (h : Within fuel (.node "for_stmt" ks)) :
    ∃ b lo hi, ks.find? (·.prod == "for_binding") = some b ∧
      b.kids.filter (·.prod == "atom") = [lo, hi] ∧ Operand fuel lo ∧ Operand fuel hi := by
  obtain ⟨b, found⟩ := h.good.has (q := "for_stmt") rfl "for_binding" (by decide +kernel)
  change ks.find? (·.prod == "for_binding") = some b at found
  have kind := List.find?_some found
  cases b with
  | leaf => cases kind
  | node p bs =>
    have eq : p = "for_binding" := eq_of_beq kind
    subst p
    have binding := h.child (List.mem_of_find?_eq_some found)
    have shape : Shapes (.seq [.term .ident, k "in", r "atom", k "..", r "atom"]) bs :=
      binding.good.rhs (q := "for_binding") rfl (by decide +kernel)
    obtain ⟨_, _, rfl, _, tail⟩ := seq_term shape
    obtain ⟨_, _, rfl, _, tail⟩ := seq_term tail
    obtain ⟨lo, _, rfl, more⟩ := seq_ref tail
    obtain ⟨_, _, rfl, _, last⟩ := seq_term more
    obtain ⟨hi, _, rfl, done⟩ := seq_ref last
    cases inv_seqNil done
    exact ⟨_, _, _, found, rfl, (binding.child (r := "atom") (js := lo) (by simp)).operand,
      (binding.child (r := "atom") (js := hi) (by simp)).operand⟩

theorem within_info (info : posInfo f pos = some pi) (h : Checked pi.stmt) :
    Within (pi.fuel / 2) pi.stmt := by
  obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.mp info
  exact ⟨h, by dsimp only; omega⟩

theorem Within.full {n : Tree} (h : Within (fuel / 2) n) : Within fuel n := by
  have := h.enough
  exact ⟨h.toChecked, by omega⟩

theorem refill_first {ks : List Tree} {e x : Tree} (found : ks.find? (·.prod == "expr") = some e)
    (name : x.prod = "expr") :
    (refill (·.prod == "expr") ks [x]).find? (·.prod == "expr") = some x := by
  induction ks with
  | nil => cases found
  | cons a ks ih =>
    by_cases hit : a.prod = "expr"
    · simp [refill, hit, name]
    · have miss : (a.prod == "expr") = false := by simp [hit]
      simp only [List.find?, miss] at found
      simp only [refill, miss, Bool.false_eq_true, ite_false, List.find?, ih found]

def Selected (fuel : Nat) (s : Tree) :=
  ∃ e, s.kids.find? (·.prod == "expr") = some e ∧ Expression fuel e

theorem selected_after {ks : List Tree} {p : String} (stmt : pi.stmt = .node p ks)
    (h : Within (pi.fuel / 2) pi.stmt)
    (which : p ∈ ["if_stmt", "match_stmt", "value_if", "give_stmt", "set_stmt"]) :
    (∀ e ∈ rowExprs pi.stmt, Original pi.fuel e) ∧ Selected pi.fuel (effective pi) := by
  rw [stmt] at h
  have get : ∃ e, ks.find? (·.prod == "expr") = some e ∧ Original pi.fuel e := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl | rfl <;> exact h.selected rfl (by decide +kernel)
  obtain ⟨e, found, orig⟩ := get
  have rows : rowExprs pi.stmt = [e] := by
    rw [stmt]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl | rfl <;>
      change (ks.find? (·.prod == "expr")).toList = [e] <;> rw [found] <;> rfl
  have all : ∀ a ∈ rowExprs pi.stmt, Original pi.fuel a := by
    rw [rows]; simpa using orig
  refine ⟨all, ?_⟩
  unfold effective
  cases move : partMove? pi.scope pi.stmt with
  | none => exact ⟨e, by simp [stmt, Tree.kids, found], orig.1⟩
  | some m =>
    obtain ⟨_, xs, good, len, eq⟩ := part_move all move
    rw [rows] at len
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
    have ready := good x List.mem_cons_self
    refine ⟨x, ?_, ready⟩
    simp only [Option.map_some, Option.getD_some, eq, stmt]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl | rfl <;> exact refill_first found ready.prod

theorem return_after {ks : List Tree} (stmt : pi.stmt = .node "return_stmt" ks)
    (h : Within (pi.fuel / 2) pi.stmt) :
    (∀ e ∈ rowExprs pi.stmt, Original pi.fuel e) ∧
    (∀ e ∈ (effective pi).kids.filter (·.prod == "expr"), Expression pi.fuel e) := by
  rw [stmt] at h
  have all : ∀ e ∈ rowExprs pi.stmt, Original pi.fuel e := by rw [stmt]; exact h.exprs rfl
  refine ⟨all, ?_⟩
  unfold effective
  cases move : partMove? pi.scope pi.stmt with
  | none => rw [stmt]; exact fun e mem => (h.exprs rfl e mem).1
  | some m =>
    obtain ⟨_, xs, good, _, eq⟩ := part_move all move
    simp only [Option.map_some, Option.getD_some, eq, stmt]
    exact filled (p := fun a => a.prod == "expr") (xs := ks) (fun e mem => (h.exprs rfl e mem).1) good

theorem expression_after {ks : List Tree} (stmt : pi.stmt = .node "expr_stmt" ks)
    (h : Within (pi.fuel / 2) pi.stmt) :
    (∀ e ∈ rowExprs pi.stmt, Original pi.fuel e) ∧
    ∃ ck rest, (effective pi).kids = .node "call" ck :: rest ∧ CallShape pi.fuel ck := by
  rw [stmt] at h
  have shape : Shapes (.seq [r "call", k ";"]) ks :=
    h.good.rhs (q := "expr_stmt") rfl (by decide +kernel)
  obtain ⟨ck, rest, rfl, _⟩ := seq_ref shape
  have call := h.child (r := "call") (js := ck) List.mem_cons_self
  have orig : Original pi.fuel (.node "expr" [.node "call" ck]) :=
    ⟨.call call.full.call, .call call.call⟩
  have one : rowExprs pi.stmt = [.node "expr" [.node "call" ck]] := by rw [stmt]; rfl
  refine ⟨by rw [one]; simpa using orig, ?_⟩
  unfold effective
  cases move : partMove? pi.scope pi.stmt with
  | none => rw [stmt]; exact ⟨ck, rest, rfl, call.full.call⟩
  | some m =>
    obtain ⟨ops, args, _, eq⟩ := single_move one orig move
    simp only [Option.map_some, Option.getD_some, eq, stmt]
    exact ⟨_, rest, by cases rest <;> rfl, call.full.call.replace args⟩

end Kernel.FormedRows
