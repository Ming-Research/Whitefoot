module

public import Whitefoot.DescribeProof.Expressions.WaitingOperands
public import Whitefoot.DescribeProof.RootTypes.Names
public import Whitefoot.DescribeProof.RootTypes.Typed
public import Whitefoot.DescribeProof.Forms.Edges

/-!
# Bindings installed by an atomic entry

The edge reads all handles, opens their states, declares the binders,
then evaluates the guard. Passing a block end adds only leaves.
-/

@[expose] public section


namespace Kernel.DescribeProof.WaitingCuts

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {fn : SourceFn} {pt : SourcePt} {stmt : Tree} {rd : ActReads σ}

private theorem guard_ordinary {pos : SPos} (outer : Ordinary rd) :
    Ordinary (guardReadsAt sp fn pos stmt rd) := by
  intro x r hit
  let bound := boundIn stmt 0 (pos ++ [0])
  change (bound ++ rd.names).lookup x = some r at hit
  rw [RootTypes.lookup_append] at hit
  cases h : bound.lookup x with
  | none =>
    rw [h] at hit
    exact outer x r hit
  | some y =>
    rw [h] at hit
    obtain rfl := Option.some.inj (show some y = some r from hit)
    obtain ⟨_, _, eq⟩ := List.mem_map.mp (StateProof.mem_of_lookup _ h)
    cases eq
    exact FormsProof.binder_own _ _

structure Changes (as : List (Act σ)) (rs : List String) : Prop where
  safe : ∀ a ∈ as, permitted a
  names : as.filterMap installed = rs

theorem Quiet.changes {as : List (Act σ)} (quiet : Quiet as) : Changes as [] :=
  ⟨fun _ h => (quiet.allowed_at h).1, List.filterMap_eq_nil_iff.mpr fun _ h => (quiet.allowed_at h).2⟩

theorem Changes.append {as bs : List (Act σ)} {rs ss : List String}
    (h : Changes as rs) (k : Changes bs ss) : Changes (as ++ bs) (rs ++ ss) :=
  ⟨fun a ha => (List.mem_append.mp ha).elim (h.safe a) (k.safe a),
    by rw [List.filterMap_append, h.names, k.names]⟩

private theorem bindings {tag : Nat → String → String} :
    ∀ (l : List ((Tree × String × String) × Nat)) {acts : List (Act σ)}, stateBinds sp rd tag l = some acts →
      Changes acts ((l.map Prod.fst).flatMap fun y => [referentName y.2.2, y.2.2])
  | [], _, h => by
    rw [stateBinds] at h
    obtain rfl := Option.some.inj h
    exact quiet_nil.changes
  | ((target, x, binder), i) :: rest, _, h => by
    rw [stateBinds] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨more, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    refine Changes.append (rs := [referentName binder, binder]) ?_ (bindings rest hr)
    refine ⟨fun a ha => ?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> trivial

private theorem edge_changes {est : List String} {k : Nat} {q : Option Arrival} {as : List (Act σ)}
    {owns : List (String × String)} {rs : List String} (changes : Changes as rs)
    {e : SymEdge σ} (he : e ∈ mkEdge fn pt est k q as none owns) : Changes e.acts rs := by
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.mp he
  suffices ∀ xs : List String, Changes (as ++ xs.map Act.leave) rs from this _
  intro xs
  have leaves : Quiet (xs.map (Act.leave (σ := σ))) := by
    intro a ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    rfl
  simpa only [List.append_nil] using changes.append leaves.changes

def namesAt (s : Tree) (pos : SPos) : List String :=
  (atomicBindings s pos).flatMap fun y => [referentName y.2, y.2]

private theorem statement_changes (outer : Ordinary rd) (silent : guardWritesOf prm src fn.name stmt = [])
    (phase : pt.phase = 0) (kind : stmt.prod = "atomic_stmt") {fuel : Nat}
    {e : SymEdge σ} (he : e ∈ stmtEdges prm sp src fn pt stmt rd fuel) :
    Changes e.acts (namesAt stmt pt.pos) := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at phase ⊢
  subst ph
  have test : testKind? stmt = none := by simp [testKind?, valueForm?, kind]
  simp only [stmtEdges, Formed.early0, test, kind, Option.getD_none, ↓reduceIte] at he
  split at he
  · rename_i b bs handles binds gs entry _ read made guard_ _
    have guard_ok : Quiet gs := by
      refine Opening.gives_use (Q := Quiet) guard_ ?_
      split
      · rename_i g guard
        have ok := (SourceGuards.guardWritesOf_nil silent guard).2
        exact Formed.gives_map (Q := fun x => Quiet x.1)
          (fun ⟨_, _⟩ found => expr_quiet (guard_ordinary outer) ok found)
          fun ⟨_, _⟩ h => quiet_append h (quiet_one rfl)
      · exact Formed.gives_some quiet_nil
    have bound := bindings _ made
    rw [List.zipIdx_map_fst, atomicBindings, List.zip_map'] at bound
    have all := ((handles_quiet outer read).changes.append bound).append guard_ok.changes
    rw [List.nil_append, List.append_nil] at all
    refine edge_changes ?_ he
    simpa only [namesAt, atomicBindings, List.flatMap_map, Function.comp_def] using all
  · cases he

theorem atomic_changes {bound : List (String × Owned)} (reads : StateReading src prm sp bound)
    (hf : fn ∈ src.fns) (stands : stmtAt fn.body pt.pos = some stmt)
    (silent : guardWritesOf prm src fn.name stmt.stmt = [])
    (phase : pt.phase = 0) (kind : stmt.stmt.prod = "atomic_stmt")
    {e : SymEdge σ} (he : e ∈ symEdgesOf prm sp src fn pt) :
    Changes e.acts (namesAt stmt.stmt pt.pos) := by
  have listed : listStage? prm src fn.name stmt.stmt pt.phase = none := by simp [listStage_eq, kind]
  simp only [symEdgesOf, stands, listed, statementMove_none (Opening.whole_atomic kind)] at he
  refine statement_changes ?_ silent phase kind he
  intro x r scope
  have here : pt.pos ∈ fnPositions fn := mem_bodyPositions stands
  have root := RootTypes.scope_root here (x := x) (r := r) scope
  have own : BindingRoot fn r := by
    rcases RootTypes.binding_root reads hf root with param | ⟨x, pos, eq, _⟩
    · exact .inl param
    · exact .inr ⟨x, pos, eq⟩
  exact own.own reads hf

end Kernel.DescribeProof.WaitingCuts
