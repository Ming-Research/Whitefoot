module

public import Whitefoot.DescribeProof.LoopRows
public import Whitefoot.CallProof.MemberInitial
public import Whitefoot.CallProof.WriteContributions
public import Whitefoot.CallProof.WriteTransport
public import Whitefoot.DescribeProof.Formed.Arrivals

/-! # External binding installations and the launch transition [PAR-2] -/

@[expose] public section


namespace Kernel.CallProof

/-- The cursor indexes the names after copy filtering and deduplication.
It identifies a binding, not the last statement that assigned it. -/
theorem cursor_binding {f : SourceFn} {m : SoloMember} {outside : List String}
    {own : ActId} {name : String} {i : Nat}
    (atCursor : ((boundRefs f m.region outside).filter
      fun n => (Place.binding own n).outsideCopies)[i]? = some name) :
    name ∈ outside ∧ (Place.binding own name).outsideCopies = true ∧
    ∃ p ∈ m.positions f, ∃ b, sourceBindingAt f p = some b ∧ b.name = name ∧
      b.declaration.all (· == m.region) = true := by
  obtain ⟨bound, plain⟩ := List.mem_filter.mp (List.mem_of_getElem? atCursor)
  unfold boundRefs at bound
  obtain ⟨names, keep⟩ := List.mem_filter.mp bound
  obtain ⟨p, pos, found⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp names)
  have outer : name ∈ outside := by simpa using (Bool.and_eq_true_iff.mp keep).1
  by_cases region : m.region.isPrefixOf p = true
  · cases src : sourceBindingAt f p with
    | none => simp [region, src, guard] at found
    | some b =>
      by_cases allowed : b.declaration.all (· == m.region) = true
      · have key : b.name = name := by simpa [region, src, allowed, guard] using found
        exact ⟨outer, plain, p, List.mem_filter.mpr ⟨pos, region⟩, b, src, key, allowed⟩
      · simp [region, src, allowed, guard] at found
        cases found
  · simp [region, guard] at found
    cases found

theorem run_receiver {f : SourceFn} {inside : Option MemberAt} {act own : ActId}
    {pi : PosInfo} {pos : SPos} {fn name : String} {refs : List String} {i : Nat}
    (atCursor : ((runMember fn f inside act pos pi refs).bound.filter
      fun n => (Place.binding own n).outsideCopies)[i]? = some name) :
    (runMember fn f inside act pos pi refs).owner own name = homeIn inside act name := by
  have bound := cursor_binding (f := f) (m := .statement pos pos) (outside := pi.here) atCursor
  exact DescribeProof.Loop.outer_owner (inside := inside) (a := act) rfl bound.1

theorem loop_receiver {f : SourceFn} {inside : Option MemberAt} {act own : ActId}
    {pi : PosInfo} {pos : SPos} {fn name : String} {refs : List String} {i : Nat}
    (atCursor : ((loopMember fn f inside act pos pi refs).bound.filter
      fun n => (Place.binding own n).outsideCopies)[i]? = some name)
    (notBinder : name ≠ loopBinder pi.stmt pos) :
    (loopMember fn f inside act pos pi refs).owner own name = homeIn inside act name := by
  have bound := cursor_binding (f := f) (m := .iteration pos) (outside := pi.header) atCursor
  apply DescribeProof.Loop.outer_owner (inside := inside) (a := act)
    (names := pi.header.filter (· != loopBinder pi.stmt pos)) rfl
  exact List.mem_filter.mpr ⟨bound.1, by simp [notBinder]⟩

/-- A transferred external reference forces the member's own reference
test to fire. The type hypothesis concerns the source binding, never a
saved formal on the wrapper. -/
theorem binds_at_cursor {ctx : MemberCtx} {outside : List String} {own : ActId}
    {name : String} {i : Nat}
    (atCursor : ((boundRefs ctx.f ctx.member.region outside).filter
      fun n => (Place.binding own n).outsideCopies)[i]? = some name)
    (external : ctx.inner.contains name = false)
    (reference : ∀ t, ctx.tys.lookup name ≠ some (.owned t)) :
    ctx.bindsReference = true := by
  obtain ⟨_, _, p, pos, b, atPos, key, _⟩ := cursor_binding (m := ctx.member) atCursor
  subst name
  unfold MemberCtx.bindsReference
  apply Bool.or_eq_true_iff.mpr
  right
  refine List.any_eq_true.mpr ⟨p, pos, ?_⟩
  have forms : ctx.formsAt p = some (b.name, b.value.bind borrowedBy) := by
    unfold FnReads.formsAt
    refine Option.bind_eq_some_iff.mpr ⟨b, atPos, ?_⟩
    cases ty : ctx.tys.lookup b.name with
    | none => rfl
    | some t =>
      cases t with
      | owned u => exact (reference u ty).elim
      | ref _ | unread _ => rfl
  rw [forms, Option.any_some]
  exact Bool.or_eq_true_iff.mpr (.inr (congrArg Bool.not external))

/-- A derived site cannot use an external reference handback with
this type reading. Explicit sites still need the transfer proof. -/
theorem rejected_handback
    {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember}
    {m : SoloMember} {cells : List String} {within : List (List SoloMember)}
    {outside : List String} {own : ActId} {name : String} {i : Nat}
    (atCursor : ((boundRefs f m.region outside).filter
      fun n => (Place.binding own n).outsideCopies)[i]? = some name)
    (external : (MemberCtx.of prm src f outer m cells within).inner.contains name = false)
    (reference : ∀ t, (MemberCtx.of prm src f outer m cells within).tys.lookup name ≠ some (.owned t)) :
    memberOf prm src f outer m cells within = none := by
  have binds := binds_at_cursor (ctx := MemberCtx.of prm src f outer m cells within)
    atCursor external reference
  cases m with
  | statement first pos =>
    cases info : posInfo f pos <;> simp [memberOf, info, binds]
  | iteration loop => simp [memberOf, binds]

#print axioms rejected_handback
#print axioms binds_at_cursor
#print axioms run_receiver
#print axioms loop_receiver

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

def declaredKey (ctx : MemberCtx) (pos : SPos) (name : String) : SitePlace :=
  ctx.name pos { place := ⟨.binding name, []⟩, ty := ctx.tys.lookup name }

/-- The cell case may change the use, but naming a whole binding
cannot add a path, an offset or a current target. -/
theorem declared_key_at {ctx : MemberCtx} {p : SPos} {name : String} {i : Nat}
    (bound : (declaredBy ctx.f p)[i]? = some name) (outer : ctx.inner.contains name = false) :
    ∃ u, (ctx.declares p .write)[i]? = some u ∧ u.own = false ∧ u.defines = true ∧
      u.use.writes = true ∧ u.place = some (declaredKey ctx p name) := by
  let q : ResolvedPlace := { place := ⟨.binding name, []⟩, ty := ctx.tys.lookup name }
  refine ⟨{ ctx.access p .write q with defines := !ctx.inner.contains name }, ?_, ?_, ?_, ?_,
    ?_⟩
  · unfold MemberCtx.declares
    cases decl : declaredBy ctx.f p with
    | nil => simp [decl] at bound
    | cons x xs =>
      rw [decl] at bound
      rw [List.getElem?_map, bound]
      rfl
  · exact outer
  · exact congrArg Bool.not outer
  · cases cell : ctx.cellOf q <;> simp [MemberCtx.access, cell, MemberCtx.otherUse, Use.writes]
  · cases cell : ctx.cellOf q <;> simp only [MemberCtx.access, cell] <;> rfl

theorem declared_binding_at {ctx : MemberCtx} {p : SPos} {name : String} {i : Nat}
    (bound : (declaredBy ctx.f p)[i]? = some name) (outer : ctx.inner.contains name = false) :
    ∃ u, (ctx.declares p .write)[i]? = some u ∧ u.own = false ∧ u.defines = true ∧
      u.use.writes = true ∧ ∃ key, u.place = some key ∧ key.place = ⟨.binding name, []⟩ := by
  obtain ⟨u, listed, own, flag, mode, place⟩ := declared_key_at bound outer
  exact ⟨u, listed, own, flag, mode, _, place, rfl⟩

/-- In a simple let the first three children are tokens. The first
contributions of its right side are the declarations, before any
effects of the expression. -/
theorem let_key_at {ctx : MemberCtx} {p : SPos} {name : String} {i : Nat}
    {before after : List SPos} {x y z : Tok} {kids : List Tree}
    (positions : ctx.member.positions ctx.f = before ++ p :: after)
    (stmt : ctx.stmt? p = some (.node "let_stmt"
      [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]))
    (simple : formOf (.node "let_stmt"
      [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]) = none)
    (kind : ownKinds .function (.node "ordinary_let_rhs" kids) = some [.write])
    (bound : (declaredBy ctx.f p)[i]? = some name) (outer : ctx.inner.contains name = false) :
    ∃ u, ctx.view.accesses[(before.flatMap ctx.statementAccesses).length + i]? = some u ∧
      u.own = false ∧ u.defines = true ∧ u.use.writes = true ∧
      u.place = some (declaredKey ctx p name) := by
  obtain ⟨u, raw, own, flag, mode, place⟩ := declared_key_at bound outer
  let rhs := Tree.node "ordinary_let_rhs" kids
  let t := Tree.node "let_stmt" [.leaf x, .leaf y, .leaf z, rhs]
  have fuel : (t.tokens.length + 1) * 128 = (t.tokens.length * 128 + 126) + 1 + 1 := by omega
  have index : (ctx.plainAccesses p t)[i]? = some u := by
    unfold MemberCtx.plainAccesses
    rw [fuel]
    let n := t.tokens.length * 128 + 126
    let visits := ctx.treeAccesses p (n+1) true rhs ++ []
    change (match formOf t with
      | none => visits
      | some _ => kindsAt (ownKinds .function t) unplaced ++ visits)[i]? = some u
    change formOf t = none at simple
    rw [simple]
    change (ctx.treeAccesses p (n+1) true rhs ++ [])[i]? = some u
    rw [List.append_nil]
    let more := kids.flatMap fun child =>
      if isNested "ordinary_let_rhs" child then [] else ctx.treeAccesses p n true child
    change (kindsAt (ownKinds .function rhs) (ctx.declares p) ++ more)[i]? = some u
    change ownKinds .function rhs = some [.write] at kind
    rw [kind]
    simp only [kindsAt, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp raw).1]
  obtain ⟨v, at_, eq, owner, defines, writes⟩ := statement_entry_at positions stmt index
  exact ⟨v, at_, owner.trans own, defines.trans flag, writes.trans mode, eq.trans place⟩

theorem let_view_at {ctx : MemberCtx} {p : SPos} {name : String} {i : Nat}
    {before after : List SPos} {x y z : Tok} {kids : List Tree}
    (positions : ctx.member.positions ctx.f = before ++ p :: after)
    (stmt : ctx.stmt? p = some (.node "let_stmt"
      [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]))
    (simple : formOf (.node "let_stmt"
      [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]) = none)
    (kind : ownKinds .function (.node "ordinary_let_rhs" kids) = some [.write])
    (bound : (declaredBy ctx.f p)[i]? = some name) (outer : ctx.inner.contains name = false) :
    ∃ u, ctx.view.accesses[(before.flatMap ctx.statementAccesses).length + i]? = some u ∧
      u.own = false ∧ u.defines = true ∧ u.use.writes = true ∧
      ∃ key, u.place = some key ∧ key.place = ⟨.binding name, []⟩ := by
  obtain ⟨u, listed, own, flag, mode, place⟩ := let_key_at positions stmt simple kind bound outer
  exact ⟨u, listed, own, flag, mode, _, place, rfl⟩

#print axioms let_view_at

/-- Declaration correspondence gives an equality of optional types.
Require a concrete selected type as well as the physical last bound.
Neither test follows from presence of all proper prefixes. -/
theorem position_of_declaration {P Q T : Type} {m : Machine P} {q : Place}
    {tc : TypeCells T} {key : Q} {ty : T} {typeOf : Q → Option T}
    {rootTy : Machine P → Root → Option T} {outside : T → Prop}
    {external : Machine P → Root → Prop} {listed : Machine P → Q → Place → Prop}
    (types : MemberDeclarationTypes tc typeOf outside rootTy external listed)
    (live : q.root.inLifetime m) (decl : rootTy m q.root = some ty)
    (parents : ∀ i, i < q.path.length → m.store.holds ⟨q.root, q.path.take i⟩ = true)
    (bound : lastPart m.store q = true)
    (source : (q.path = [] ∧ typeOf key = some ty) ∨
      (listed m key q ∧ ∃ v u, m.store.root? q.root = some (.owned v) ∧ typeOf key = some u)) :
    PositionTyped tc m.store q (some ty) (typeOf key) := by
  refine ⟨?_, ty, ?_⟩
  · have existsRoot : m.store.rootExists q.root = true := by
      cases eq : q.root with
      | binding act name =>
        rw [eq] at live
        change act ∈ m.store.acts at live
        simpa [Store.rootExists] using live
      | _ => rfl
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨existsRoot,
      List.all_eq_true.mpr fun i mem => parents i (List.mem_range.mp mem)⟩, bound⟩
  · rcases source with ⟨nil, same⟩ | ⟨mem, v, u, held, known⟩
    · exact ⟨ty, rfl, same, .inl ⟨nil, rfl⟩⟩
    have walk := types.places m key q mem ty v decl held
    rw [known] at walk
    exact ⟨u, rfl, known, .inr ⟨v, held, u, known,
      walk.imp_right fun word => ⟨Option.some.inj word.1, word.2⟩⟩⟩

#print axioms position_of_declaration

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
