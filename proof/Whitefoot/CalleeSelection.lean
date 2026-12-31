module

public import Whitefoot.CalleeCover
public import Whitefoot.OwnProofs.Common
public import Whitefoot.OwnProofs.Cover

/-! # From the actual selection to the part a statement can name -/

@[expose] public section


namespace Kernel.Begun

variable {b : Begun} {y : StrandId} {act : ActId} {q : SitePlace}
  {write : Bool} {d : Place}

/-- An evaluation may know more offsets than the retained row. Its
values for the ones the row supplies must agree with that row. -/
def Agrees (b : Begun) (y : StrandId) (act : ActId) (q : SitePlace) (v : Valuation) : Prop :=
  ∀ i ∈ (b.knownPath y act q).steps.flatMap StepR.syms, b.symbol y act q i = some (v i)

theorem selection_eq {v : Valuation} (same : b.Agrees y act q v) :
    b.selection y act q = concretize siteCells v b.machine.store act (b.knownPath y act q) := by
  unfold selection
  apply concretize_congr
  intro i mem
  rw [same i mem]
  rfl

theorem known_prefix (b : Begun) (y : StrandId) (act : ActId) (q : SitePlace) :
    (b.knownPath y act q).steps <+: q.place.duringCall.steps := by
  exact ⟨q.place.duringCall.steps.dropWhile fun s =>
    s.syms.all fun i => (b.symbol y act q i).isSome, List.takeWhile_append_dropWhile⟩

/-- A resolved location can extend the known path. A referent step
requires a new target, so it cannot justify this prefix rule. -/
theorem prefix_hit {l : Loc String} {v : Valuation}
    (root : l.known.root = q.place.root)
    (front : (b.knownPath y act q).steps <+: l.known.steps)
    (same : b.Agrees y act q v) (resolved : l.known.hasDeref = false)
    (hit : concretizesB siteCells v b.machine.store act l d = true)
    (stored : write = true → l.stored siteCells v b.machine.store act d = true) :
    ∃ p ∈ b.stands y act write q, p.covers d = true := by
  let known := b.knownPath y act q
  have cut : l.known.take known.steps.length = known := by
    obtain ⟨rest, eq⟩ := front
    change known.steps ++ rest = l.known.steps at eq
    change (⟨l.known.root, l.known.steps.take known.steps.length⟩ : RPlace String) =
      ⟨q.place.root, known.steps⟩
    rw [← eq, List.take_left, root]
  obtain ⟨p, mem, covers⟩ := accessedPrefix resolved hit stored known.steps.length
  rw [cut, ← selection_eq same] at mem
  refine ⟨p, ?_, covers⟩
  unfold stands
  cases sel : b.selection y act q <;> rw [sel] at mem <;> exact mem

/-- The same data route is available to an independently evaluated
operand. No indexed machine access or successful enclosing row is needed. -/
theorem listed {a : Access} {u : FootAccess SitePlace} {k : Nat}
    (external : u.own = false) (mode : a.writes = true → u.use.writes = true)
    (loc : u.place = some q) (hit : ∃ p ∈ b.stands y act a.writes q, p.covers a.place = true) :
    u.Covers (b.reading y act) k a := by
  obtain ⟨p, mem, covers⟩ := hit
  exact ⟨external, mode, .inr (.inl ⟨q, p, loc, reached mem, covers⟩)⟩

/-- A position word is only a read. For a cell the data must also
be selected by this very row and activation. -/
theorem listed_word {a : Access} {u : FootAccess SitePlace} {k : Nat} {w : SitePlace}
    (external : u.own = false) (read : a.writes = false) (loc : u.place = some q)
    (word : w ∈ q.positionReads) (hit : ∃ p ∈ b.stands y act false w, p.covers a.place = true)
    (joint : u.use.cell? = none ∨ ∃ x, x ∈ b.stands y act false q) :
    u.Covers (b.reading y act) k a := by
  obtain ⟨p, mem, covers⟩ := hit
  refine ⟨external, by simp [read], .inr (.inr ⟨read, q, p, loc, ⟨w, word, mem⟩, covers, ?_⟩)⟩
  rcases joint with none | ⟨x, data⟩
  · exact .inl none
  · exact .inr ⟨x, data, data, w, word, mem⟩

/-- In particular, a full evaluation of the named path is covered
even when the retained row stops before its last selector. -/
theorem listed_path {a : Access} {u : FootAccess SitePlace} {k : Nat} {v : Valuation}
    (external : u.own = false) (mode : a.writes = true → u.use.writes = true)
    (loc : u.place = some q) (same : b.Agrees y act q v)
    (resolved : q.place.duringCall.hasDeref = false)
    (hit : concretizesB siteCells v b.machine.store act (.path q.place.duringCall) a.place = true)
    (stored : a.writes = true →
      (Loc.path q.place.duringCall).stored siteCells v b.machine.store act a.place = true) :
    u.Covers (b.reading y act) k a :=
  listed external mode loc (prefix_hit (l := .path q.place.duringCall) rfl
    (known_prefix b y act q) same resolved hit stored)

/-- A delayed step may still owe coverage of a retained access.
Independent operand evaluation only starts on a current row. -/
theorem no_member_operand {c : SiteCode} {den : Denotes SitePlace} {m : Machine SourcePt}
    {s : StrandId} {k : MemberKey} (absent : m.ownRow? y s = none) :
    OperandCovers c den m y s k := by
  intro q x t atom st f fs pi out events ctl row
  rw [absent] at row
  contradiction

theorem no_callee_operand {c : SiteCode} {m : Machine SourcePt} {s : StrandId}
    {f : Frame SourcePt} (absent : m.ownRow? y s f.act = none) :
    CalleeOperandCovers c m y s f := by
  intro q g r t atom st h fs pi out events ctl row
  rw [absent] at row
  contradiction

#print axioms listed_path
#print axioms no_member_operand
#print axioms no_callee_operand
#print axioms prefix_hit
#print axioms listed
#print axioms listed_word

end Kernel.Begun
