import Whitefoot.ConcurrencyProof.MemberAccumulates
import Whitefoot.ConcurrencyProof.HeldRows

/-! # The row at which a member keeps the value of a cell

A `let` of one binding inside a member writes the member's own storage. Where its
right side names one binding, a cell or a temporary, the row copies what that
holds (`LetPoint.copies`); where it is one operation over what a binding holds and
an operand, the row computes the operation (`LetPoint.accumulates`). It displaces
nothing and owes only what the scopes it leaves owe. A `let` no statement follows
has no such row: it reaches no control (`Dead`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L2's rows, for part L12.
-/

namespace Kernel
namespace Varied

open Operand

/-- Two continuations alike at every value take a value alike. -/
theorem Gives.congr {ι Q : Type} {r : StrandReach} {V : Root → Bool} {s : Store} {t : ι → Store} {whole : Row Q}
    {k k' : Held → Row Q} {b : Owned} {v : ι → Owned} {s' : Store} {evs : List RowEvent} {ctl : Control Q}
    (h : Gives r V s t whole k b v s' evs ctl) (same : ∀ u, k (.owned u) = k' (.owned u)) :
    Gives r V s t whole k' b v s' evs ctl := by
  intro i
  obtain ⟨s₁, t₁, before, alike, left, right, ok, run⟩ := h i
  exact ⟨s₁, t₁, before, alike, left, right, by rw [← same]; exact ok, by rw [← same]; exact run⟩

/-- An operation over two atoms starts nothing. -/
theorem starts_of_binary {prm : RowParams} {src : Source} {caller : String} {e : Tree} {z : String × Tree × Tree}
    (h : binaryRow? prm src e = some z) :
    spawnOf prm src e = none ∧ instanceOf? prm src caller (some "spawn") e = none := by
  unfold binaryRow? at h
  unfold spawnOf spawnCall? instanceOf?
  split at h
  · rename_i kids
    simp only [kids, and_self]
  · rename_i kids
    simp only [kids, and_self]
  · rename_i kids
    split at h
    · rename_i call _ _
      simp only [kids]
      constructor
      · split
        · rename_i got
          split at got
          · cases got
            simp only [call]
          · cases got
        · rfl
      · simp only [call, ite_self]
    · cases h
  · cases h

/-- A point at which member `w` runs the first row of a `let` of one binding, `x`
in the source, to the value of the expression `e`. -/
structure LetPoint (c : SiteCode) (w : MemberAt) (pt : SourcePt) (f : SourceFn) (pi : PosInfo) (x : Tok)
    (e : Tree) : Prop where
  launch : c.siteAt pt = none
  role : pt.caller = some (.member w)
  member : c.hasMember w = true
  first : pt.phase = 0
  fn : c.base.source.fn? pt.fn = some f
  info : posInfo f pt.pos = some pi
  shape : ∃ a b d : Tok, pi.stmt =
    .node "let_stmt" [.leaf a, .leaf x, .leaf b, .node "ordinary_let_rhs" [e, .leaf d]]
  expr : e.prod = "expr"
  value : valueForm? pi.stmt = none
  tuple : ∀ r, formOf pi.stmt ≠ some (r, "tuple")
  parts : ∀ r, formOf pi.stmt ≠ some (r, "destructure")
  unmoved : partMove? pi.scope pi.stmt = none
  own : w.isOuter (binderName x.text pt.pos) = false

namespace LetPoint

variable {c : SiteCode} {w : MemberAt} {pt : SourcePt} {f : SourceFn} {pi : PosInfo} {x : Tok} {e : Tree} {act : ActId}

theorem fuel (h : LetPoint c w pt f pi x e) : pi.fuel = pi.stmt.tokens.length * 4 + 5 + 3 := by
  obtain ⟨s0, _, rfl⟩ := Option.map_eq_some_iff.mp h.info
  rfl

/-- The row there, where the right side calls nothing. -/
theorem row (h : LetPoint c w pt f pi x e) (call : callOf c.marking.base.params c.base.source e = none)
    (spawn : spawnOf c.marking.base.params c.base.source e = none)
    (object : objectOf c.marking.base.params c.base.source e = none)
    (instance_ : instanceOf? c.marking.base.params c.base.source pt.fn none e = none)
    (started : instanceOf? c.marking.base.params c.base.source pt.fn (some "spawn") e = none) :
    (Code.rowAt c pt act : Row SourcePt) = w.row act
      (withExpr c.marking.base.params c.base.source act pi.scope pi.fuel e fun v =>
        .write (.binding act (binderName x.text pt.pos)) v
          (edge (fun q _ => q) c.marking.base.params posInfo f act pt.pos pt.phase [] pi.next [])) := by
  obtain ⟨a, b, d, shape⟩ := h.shape
  rw [member_row h.launch h.role h.member h.first h.fn h.info (by rw [shape]; rfl) h.unmoved,
    let_row (pt := { pt with caller := none }) shape h.expr h.value h.first h.tuple h.parts call spawn object
      instance_ started]

/-- What the row does with a value. -/
theorem last (h : LetPoint c w pt f pi x e) (v : Held) :
    let after : Row SourcePt := w.row act (.write (.binding act (binderName x.text pt.pos)) v
      (edge (fun q _ => q) c.marking.base.params posInfo f act pt.pos pt.phase [] pi.next []))
    Dead after ∨ ∃ ctl, Transfers ctl ∧
      after = .write (.binding act (binderName x.text pt.pos)) (w.held act v) (.finish ctl) := by
  dsimp only
  rw [MemberAt.row, place_own w act h.own]
  rcases edge_transfers (mk := fun q _ => q) (prm := c.marking.base.params) (info := posInfo) (f := f) (act := act)
      (pos := pt.pos) (phase := pt.phase) (established := []) (target := pi.next) (first := []) with
    ⟨why, out⟩ | ⟨C, eq, ⟨_, q, rfl⟩ | ⟨ends, more, q, rfl⟩⟩
  · rw [out]
    exact .inl True.intro
  · rw [eq]
    exact .inr ⟨_, .inl ⟨_, rfl⟩, rfl⟩
  · rw [eq]
    exact .inr ⟨_, .inr ⟨_, _, _, rfl⟩, rfl⟩

/-- The end of the row, which is one at every value. -/
theorem end_ (h : LetPoint c w pt f pi x e) :
    (∀ v, Dead (w.row act (.write (.binding act (binderName x.text pt.pos)) v
      (edge (fun q _ => q) c.marking.base.params posInfo f act pt.pos pt.phase [] pi.next [])))) ∨
    ∃ ctl, Transfers ctl ∧ ∀ v, w.row act (.write (.binding act (binderName x.text pt.pos)) v
      (edge (fun q _ => q) c.marking.base.params posInfo f act pt.pos pt.phase [] pi.next [])) =
        .write (.binding act (binderName x.text pt.pos)) (w.held act v) (.finish ctl) := by
  rcases h.last (act := act) (.owned (.agg false "" .nil)) with dead | ⟨ctl, goes, eq⟩
  · refine .inl fun v => ?_
    rw [MemberAt.row] at dead ⊢
    exact dead
  · refine .inr ⟨ctl, goes, fun v => ?_⟩
    rw [MemberAt.row, place_own w act h.own] at eq ⊢
    injection eq with _ _ rest
    rw [rest]

/-- The row at which a member copies what a whole binding `o` holds. -/
theorem copies (h : LetPoint c w pt f pi x e) {p o : String} {t : Tok} (copy : e = .node p [named t])
    (found : pi.scope.lookup t.text = some o) :
    Dead (Code.rowAt c pt act : Row SourcePt) ∨ ∃ ctl, Transfers ctl ∧
      (Code.rowAt c pt act : Row SourcePt) = .read (w.place act (.binding act o)) fun v =>
        .write (.binding act (binderName x.text pt.pos)) (w.held act v) (.finish ctl) := by
  have made := h.row (act := act) (by rw [copy]; rfl) (by rw [copy]; rfl) (by rw [copy]; rfl) (by rw [copy]; rfl)
    (by rw [copy]; rfl)
  rw [h.fuel, copy] at made
  rw [made, (copy_row (caller := pt.fn) found).2.2.2, MemberAt.row]
  rcases h.end_ (act := act) with dead | ⟨ctl, goes, eq⟩
  · exact .inl dead
  · exact .inr ⟨ctl, goes, congrArg _ (funext eq)⟩

/-- The row at which a member computes one operation over what a whole binding
`o` holds and an operand. -/
theorem accumulates (h : LetPoint c w pt f pi x e) {o row : String} {atom : Tree} {t : Tok} {left : Bool}
    (binary : binaryRow? c.base.params c.base.source e =
      some (row, if left then named t else atom, if left then atom else named t))
    (found : pi.scope.lookup t.text = some o) :
    Dead (Code.rowAt c pt act : Row SourcePt) ∨ ∃ ctl, Transfers ctl ∧
      (Code.rowAt c pt act : Row SourcePt) = accRow left (c.base.params.operation row [])
        (w.place act (.binding act o)) (c.operandRow pt act pi atom) fun v =>
          .write (.binding act (binderName x.text pt.pos)) (w.held act v) (.finish ctl) := by
  have binary : binaryRow? c.marking.base.params c.base.source e =
      some (row, if left then named t else atom, if left then atom else named t) := binary
  obtain ⟨spawn, started⟩ := starts_of_binary (caller := pt.fn) binary
  obtain ⟨call, object, instance_, runs⟩ :=
    operation_row (Q := SourcePt) (act := act) (caller := pt.fn) (n := pi.stmt.tokens.length * 4 + 5) binary found
  have operand : c.operandRow pt act pi atom =
      w.operand act (withAtom c.marking.base.params c.base.source act pi.scope pi.fuel atom back) := by
    unfold SiteCode.operandRow
    rw [h.role]
    rfl
  rw [h.row call spawn object instance_ started, operand, h.fuel, runs, row_accRow]
  rcases h.end_ (act := act) with dead | ⟨ctl, goes, eq⟩
  · exact .inl (Dead.accRow fun v => dead _)
  · exact .inr ⟨ctl, goes, accRow_congr fun v => eq _⟩

end LetPoint

end Varied
end Kernel
