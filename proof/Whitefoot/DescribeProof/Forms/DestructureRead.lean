module

public import Whitefoot.DescribeProof.Forms.Coded
public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.RowActsStatements.Common

/-!
# The whole read on a destructuring edge (#2122)

The place walk is followed by a read at its exact path. The suffix
includes any field reads, consumption, declarations and scope exits.
No field need be bound for the whole read to witness use of the path.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof.Formed

variable {σ : StateSetting}

/-- The name an act of the statement's first row gives. -/
def firstName (pos : SPos) (tag : String) : String := s!"{pos}.{0} {tag}"

/-- Forming the read of a place asks that the root it reads is in the state, so
the place is in use, and the read names the place as its walk does. -/
theorem reading_inUse_and_path {q : PlaceAt} {name : String} {act : Act σ} (h : q.reading name = some act) {st : State σ}
    (formed : act.formedIn st = true) (later : List (Act σ)) :
    q.InUse st (act :: later) ∧ ∃ path ∈ q.paths, act.place? = some path := by
  cases root : q.root with
  | some r =>
    simp only [PlaceAt.reading, root, Option.some.injEq] at h
    subst h
    have listed : (⟨.root r, q.path⟩ : ActPath) ∈ q.paths := by simp [PlaceAt.paths, root]
    refine ⟨⟨fun _ r' same => ?_, .inr ⟨_, List.mem_cons_self, _, listed, [], by simp [Act.place?]⟩,
      fun none_ => absurd (root.symm.trans none_) (by simp)⟩, _, listed, rfl⟩
    rw [root] at same
    cases same
    have typed : st.capturePath r q.path = true := by
      cases there : st.capturePath r q.path with
      | true => rfl
      | false => simp [Act.formedIn, there] at formed
    cases now : st.rootVer r with
    | some _ => rfl
    | none => simp [State.capturePath, State.versionType, now] at typed
  | none =>
    cases through : q.through with
    | none => simp [PlaceAt.reading, root, through] at h
    | some ref =>
      simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at h
      subst h
      have listed : (⟨.through ref, q.path⟩ : ActPath) ∈ q.paths := by simp [PlaceAt.paths, through]
      refine ⟨⟨fun own => absurd (through.symm.trans own) (by simp),
        .inr ⟨_, List.mem_cons_self, _, listed, [], by simp [Act.place?]⟩, fun _ ref' same => ?_⟩, _, listed, rfl⟩
      rw [through] at same
      cases same
      cases known : st.placesKnown ref with
      | true => rfl
      | false => simp [Act.formedIn, known] at formed

/-- Split a generated edge immediately before the whole read. -/
theorem destructure_prefix {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
    {name : String} {pos : SPos} {caller : Option SiteCaller} {stmt : Tree} {rd : ActReads σ} {fuel : Nat}
    {k : String} {p : Tree} {edge : SymEdge σ}
    (kind : stmt.prod = "let_stmt") (test : testKind? stmt = none) (form : formOf stmt = some (k, "destructure"))
    (target : stmt.kids.find? (·.prod == "place") = some p)
    (member : edge ∈ stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ stmt rd fuel) :
    ∃ (acts : List (Act σ)) (q : PlaceAt) (value : Act σ) (later : List (Act σ)), placeActs rd (firstName pos "value") fuel p = some (acts, q) ∧
      q.reading (firstName pos "value") = some value ∧ edge.acts = acts ++ value :: later := by
  cases gives : placeActs rd s!"{pos}.{0} {"value"}" fuel p with
  | none =>
    simp only [stmtEdges, early0, test, kind, form, target, gives, Option.getD_none, ↓reduceIte,
      List.not_mem_nil] at member
  | some found =>
    obtain ⟨acts, q⟩ := found
    simp only [stmtEdges, early0, test, kind, form, target, gives, Option.getD_none, ↓reduceIte] at member
    split at member
    · rename_i value bs ends isValue binds ended
      unfold mkEdge at member
      obtain ⟨⟨⟨dst, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 member
      simp only [List.append_assoc, List.cons_append]
      exact ⟨acts, q, value, _, gives, isValue, rfl⟩
    · exact absurd member List.not_mem_nil

/-- Apply the formation check at the end of the place walk. -/
theorem destructure_inUse {st : State σ} {edge : SymEdge σ} {acts later : List (Act σ)}
    {q : PlaceAt} {name : String} {value : Act σ} (read : q.reading name = some value)
    (splitEdge : edge.acts = acts ++ value :: later) (formed : st.actsFormed edge.acts = true) :
    q.InUse (st.applyAll acts) (value :: later) ∧ ∃ path ∈ q.paths, value.place? = some path := by
  rw [splitEdge, actsFormed_append, Bool.and_eq_true] at formed
  have rest := formed.2
  rw [State.actsFormed, Bool.and_eq_true] at rest
  exact reading_inUse_and_path read rest.1 later

end Kernel.FormsProof
