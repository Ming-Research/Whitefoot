import Whitefoot.CallProof.WriteAssignments
import Whitefoot.CallProof.WriteTransport
import Whitefoot.CallProof.WriteVisits

/-! # Apply the assignment contribution to a physical write [PAR-1] -/

namespace Kernel.CallProof

variable {T : Type} {tc : TypeCells T} {ty : T}

theorem PositionTyped.owned_path {S : Store} {q : Place} {want : Option T} {v : Owned}
    (position : PositionTyped tc S q (some ty) want)
    (occupied : S.root? q.root = some (.owned v)) :
    ConcretePath tc ty v q.path want := by
  obtain ⟨_, root, u, eq, wantEq, how⟩ := position
  have same := Option.some.inj eq
  subst root
  rcases how with ⟨whole, rfl⟩ | ⟨w, held, path⟩
  · exact ⟨_, wantEq, .inl (by rw [whole]; rfl)⟩
  · cases held.symm.trans occupied
    exact path

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j d t n : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey} {a b : Access} {typeOf : SitePlace → Option T}
  {view : LaunchReading SourcePt SitePlace T}

/-- The selected write may be earlier than the access being typed.
The physical ancestor has the actual root and the original path, so
the type inputs apply to just that position. -/
theorem MemberLaunch.assignment_after [DecidableEq T]
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (start : j ≤ d) (lt : t < p)
    {turn ordinal : Nat} {actor : ActId} {who : StrandId}
    (hit : CoveringWrite ms d t n y a turn ordinal who actor b)
    (writers : CoverWriters ms j t n y a)
    (shortest : ∀ i h z x e, CoveringWrite ms d t n y a i h z x e →
      b.place.path.length ≤ e.place.path.length)
    {ctx : MemberCtx} {pos : SPos} {before after : List SPos}
    {s target : Tree} {rest : List Tree} {h : Nat} {q : Option ResolvedPlace}
    (member : (view.views g.point).member k.index = ctx.view)
    (positions : ctx.member.positions ctx.f = before ++ pos :: after)
    (stmt : ctx.stmt? pos = some (.node "set_stmt" (s :: target :: rest)))
    (kind : ownKinds .function (.node "set_stmt" (s :: target :: rest)) = some [.write])
    (operand : (ctx.placesAt pos target
      (!callsOut ctx.prm ctx.src (.node "set_stmt" (s :: target :: rest))))[h]? = some q)
    (external : ∀ r name, q = some r → r.place.root = .binding name → ctx.inner.contains name = false)
    (names : CellsAtLaunch c env view) (clear : ¬ Race (ms j).trace)
    (resolved : ∀ key, (regionAccess ctx pos .write q).place = some key →
      ∃ loc v sel base suffix,
        view.loc g.point key = some loc ∧ view.value (ms j) g k.index key v ∧
        view.Stands (ms j) g v loc.duringCall ∧
        loc.duringCall.select (view.cells g.point) v (view.store (ms j) g) g.act
          (view.targets (ms j) g) = some sel ∧ base ∈ sel.reach ∧
        let original := view.place g.point g.act base
        let logical := original.below suffix
        let physicalPlace : Place := ⟨b.place.root, original.path⟩
        ((b.place = logical ∧ ¬ CopyRoot b.place.root) ∨
          (CopyRoot b.place.root ∧ logical.outsideCopies = true ∧ b.place = logical.redirectBy st.redirect ∧
            ∀ cell ∈ cells, cell.places.covers logical ≠ true)) ∧
        (∀ i, d < i → i ≤ t → b.place.root.inLifetime (ms i)) ∧
        PositionTyped tc (ms (d+1)).store physicalPlace (some ty) (typeOf key)) :
    WriteAtLaunch view.views (physical c view.views (launchDenotes view)) tc typeOf
      (ms j) (ms t) g k a ty := by
  obtain ⟨u, atIndex, place, own, flag, mode⟩ := set_view_at positions stmt kind operand
  have mem : u ∈ ((view.views g.point).member k.index).accesses := by
    rw [member]
    exact List.mem_of_getElem? atIndex
  refine ⟨u, mem, ?_, mode, fun h => (Bool.false_ne_true (flag.symm.trans h)).elim, ?_⟩
  · rw [own]
    cases q with
    | none => rfl
    | some r =>
      simp only [regionAccess, MemberCtx.access]
      split
      · exact external r _ rfl (by assumption)
      · rfl
  cases keyAt : (regionAccess ctx pos .write q).place with
  | none => exact .inl (place.trans keyAt)
  | some key =>
    have listed := place.trans keyAt
    obtain ⟨loc, v, sel, base, suffix, lookup, value, stands, selected, reached, route, active, old⟩ :=
      resolved key keyAt
    let original := view.place g.point g.act base
    have denotes : launchDenotes view (ms j) g k.index key original :=
      ⟨⟨u, mem, listed⟩, loc, v, lookup, value, stands, sel, selected, base, reached, rfl⟩
    have over : original.covers (original.below suffix) = true :=
      ov_covers_iff.mpr ⟨rfl, ⟨suffix, rfl⟩⟩
    obtain ⟨dest, _, covers, path, den⟩ := L.selected_write names clear denotes over route
    have root := (ov_covers_iff.mp covers).1
    have eq : (⟨b.place.root, original.path⟩ : Place) = dest := by
      rw [root, ← path]
    have prior : PositionTyped tc (ms (d+1)).store dest (some ty) (typeOf key) := by
      rw [← eq]
      exact old
    have bound := hit.within
    have lo := hit.after
    have now := after_installation (q := dest) run start (by omega) lt
      (fun i low high => by rw [← root]; exact active i low high)
      writers shortest covers hit.cover prior
    refine .inr ⟨key, dest, listed, den, ov_covers_trans covers hit.cover, ?_, ?_⟩
    · obtain ⟨_, _, u', _, found, _⟩ := now
      exact ⟨u', found⟩
    · intro v' owned
      apply now.owned_path
      rwa [← root, ← (ov_covers_iff.mp hit.cover).1]

#print axioms PositionTyped.owned_path
#print axioms MemberLaunch.assignment_after

end Kernel.CallProof
