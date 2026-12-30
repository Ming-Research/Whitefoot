import Whitefoot.CallProof.MemberInitial
import Whitefoot.CallProof.WriteContributions
import Whitefoot.CallProof.WriteTransport
import Whitefoot.DescribeProof.Formed.Arrivals

/-! # External binding installations and the launch transition [PAR-2] -/

namespace Kernel.CallProof

/-- An iteration's region is a block. A statement declaring a binding
has odd position length, so it cannot be that block itself. -/
theorem external_statement {f : SourceFn} {m : SoloMember} {pos : SPos} {name : String}
    (member : pos ∈ m.positions f) (decl : name ∈ declaredBy f pos)
    (outside : (declaredInside m f).contains name = false)
    (header : ∀ loop, m = .iteration loop → ∃ s, stmtAt f.body loop = some s) :
    ∃ first, m = .statement first pos := by
  have eq := external_declaration member decl outside
  cases m with
  | statement first here =>
    change pos = here at eq
    exact ⟨first, by rw [eq]⟩
  | iteration loop =>
    obtain ⟨s, atLoop⟩ := header loop rfl
    have odd := DescribeProof.Formed.stmtAt_length _ _ _ atLoop
    change pos = loop ++ [0] at eq
    cases atPos : stmtAt f.body pos with
    | none => simp [declaredBy, atPos] at decl
    | some stmt =>
      have len := DescribeProof.Formed.stmtAt_length _ _ _ atPos
      rw [eq, List.length_append, List.length_singleton] at len
      omega

/-- The cell case may change the use, but naming a whole binding
cannot add a path, an offset or a current target. -/
theorem declared_binding_at {ctx : MemberCtx} {p : SPos} {name : String} {i : Nat}
    (bound : (declaredBy ctx.f p)[i]? = some name) (outer : ctx.inner.contains name = false) :
    ∃ u, (ctx.declares p .write)[i]? = some u ∧ u.own = false ∧ u.defines = true ∧
      u.use.writes = true ∧ ∃ key, u.place = some key ∧ key.place = ⟨.binding name, []⟩ := by
  let q : ResolvedPlace := { place := ⟨.binding name, []⟩, ty := ctx.tys.lookup name }
  refine ⟨{ ctx.access p .write q with defines := !ctx.inner.contains name }, ?_, ?_, ?_, ?_,
    ctx.name p q, ?_, rfl⟩
  · unfold MemberCtx.declares
    cases decl : declaredBy ctx.f p with
    | nil => simp [decl] at bound
    | cons x xs =>
      rw [decl] at bound
      rw [List.getElem?_map, bound]
      rfl
  · exact outer
  · simp [outer]
  · cases cell : ctx.cellOf q <;> simp [MemberCtx.access, cell, MemberCtx.otherUse, Use.writes]
  · cases cell : ctx.cellOf q <;> simp only [MemberCtx.access, cell] <;> rfl

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j t n : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey} {a : Access}

theorem MemberLaunch.keeps_root (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) {r : Root} (live : r.inLifetime (ms j)) :
    (ms (j+1)).store.root? r = (ms j).store.root? r := by
  have inv := FrameStep.inv_reaches (run.started (Nat.le_of_lt L.begins.lt)) (FrameStep.inv_start c)
  apply Eq.symm
  apply L.initial
  intro act name eq
  rw [eq] at live
  exact inv.acts act live

theorem MemberLaunch.keeps_position {T : Type} {tc : TypeCells T} {q : Place}
    {root selected : Option T}
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (live : q.root.inLifetime (ms j))
    (nextLive : q.root.inLifetime (ms (j+1)))
    (typed : PositionTyped tc (ms j).store q root selected) :
    PositionTyped tc (ms (j+1)).store q root selected := by
  have edits : FrameStep.Edits (fun _ _ => False) q.root (ms j).store (ms (j+1)).store :=
    .same .refl (L.keeps_root run live)
  apply typed.keep edits (fun _ _ bad _ => bad.elim)
  cases eq : q.root with
  | binding act name =>
    rw [eq] at nextLive
    change act ∈ (ms (j+1)).store.acts at nextLive
    simpa [Store.rootExists] using nextLive
  | _ => rfl

/-- Only the selected installation must be in the disputed turn.
Its ordinal can be earlier, and no later turn is constrained. -/
theorem MemberLaunch.empty_at_installation
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (lt : t < p)
    {h : Nat} {z : StrandId} {x : ActId} {b : Access}
    (hit : CoveringWrite ms j t n y a t h z x b)
    (writers : CoverWriters ms j t n y a) (fresh : FreshIn ms j t h y b)
    (live : ∀ u, j ≤ u → u ≤ t → b.place.root.inLifetime (ms u))
    (empty : (ms j).store.root? b.place.root = none) :
    (ms t).store.root? a.place.root = none := by
  have early := hit.after
  rw [(ov_covers_iff.mp hit.cover).1]
  apply (writers.restrict hit).empty fresh run early lt
  · intro act name root
    have first := live (j+1) (Nat.le_succ _) early
    have last := live t (Nat.le_of_lt early) (Nat.le_refl _)
    rw [root] at first last
    exact ⟨first, last⟩
  · exact (L.keeps_root run (live j (Nat.le_refl _) (Nat.le_of_lt early))).trans empty

#print axioms external_statement
#print axioms declared_binding_at
#print axioms MemberLaunch.keeps_position
#print axioms MemberLaunch.empty_at_installation

end Kernel.CallProof
