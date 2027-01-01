module

public import Whitefoot.DescribeProof.Forms.Holding
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.Others.Roots
public import Whitefoot.DescribeProof.RootTypes.Slots
public import Whitefoot.DescribeProof.ScopeRows
public import Whitefoot.DescribeProof.StartEdges

/-!
# Each binding a state has a root for is in scope at its point (part L8, #2350)

The edges of a point bring on only roots their targets keep (`symEdges_brings`),
so the walk over a function's code keeps every binding's root to the points where
the binding is in scope (`root_kept`). A binding declared inside a statement has
no root in a state before that statement, whatever slot an earlier run of the
statement may have left.
-/

@[expose] public section


namespace Kernel.DescribeProof.ScopeRoots

open FormsProof (leavingScope)
open RootTypes (Finishing leaving AllWanted Typed WalkOk At EdgeKeeps Want Clean Reached goneOn applyAll_wf
  base_all part_placed walk_ok entry_formed)
open AtomicPoints (leaving_inj)
open StateProof
open _root_.Kernel.DescribeProof.Formed hiding Plain Goes

variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt} {t s : Tree} {r : String} {est : List String}

section Source

variable {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {ty : SourceTyping}
include reads hf

/-! ## A statement's rows -/

/-- The same for a point at any phase. -/
theorem row_brings (stands : stmtAt f.body pt.pos = some t) (self : s.stmt = s)
    (prod : s.prod = t.stmt.prod) (form : valueForm? s = none → valueForm? t.stmt = none)
    (starts : (spawnBinding? s).isSome = true → (spawnBinding? t).isSome = true)
    (later : pt.phase = 0 → s.prod ≠ "for_stmt" ∧ s.prod ≠ "atomic_stmt") (rd : ActReads σ) (fuel : Nat) :
    AllBring f pt (stmtEdges prm sp src f pt s rd fuel) := by
  have kind : prodAt f.body pt.pos = some t.stmt.prod := by simp [prodAt, stands]
  by_cases twelve : pt.phase = 12
  · exact stmtEdges_finish reads hf stands prod (by rw [twelve]; exact .inr (.inr (.inl rfl))) (.inl twelve) rd fuel
  by_cases ends : t.stmt.prod = "let_stmt" ∧ Finishing pt.phase
  · exact stmtEdges_finish reads hf stands prod ends.2 (.inr ends.1) rd fuel
  · exact stmtEdges_brings reads hf stands self prod form starts
      ⟨fun is fin => ends ⟨Option.some.inj (kind.symm.trans is), fin⟩, twelve⟩ later rd fuel

omit reads hf in
/-- What is in scope at the header of a statement that is no binding is kept at the
phases that read it. -/
theorem header_kept {pos : SPos} {phase : Nat} (stands : stmtAt f.body pos = some t)
    (ne : t.stmt.prod ≠ "let_stmt") (at_ : phase = 2 ∨ phase = 7) (mem : r ∈ scopeOfPoint f pos 2) :
    Kept f pos phase r := by
  obtain ⟨i, info, _, _, header, _⟩ := point_info stands
  have away : ¬(phase = 0 ∨ phase = afterPartMove) := by
    unfold afterPartMove
    omega
  unfold Kept
  rw [ite_eq_right away]
  refine .inr (.inr ⟨?_, fun valued => absurd valued (other_valued (by simp [prodAt, stands]) ne)⟩)
  have scope : pointScopeBy posInfo f pos phase = i.header := by
    rcases at_ with rfl | rfl <;> simp [pointScopeBy, info, leavePhase]
  rw [scope, header]
  exact mem

omit reads hf in
theorem first_kept {pos : SPos} (before : r ∈ rootsBefore f pos) (apart : ∀ y, r ≠ binderName y pos) :
    Kept f pos 0 r := by
  unfold Kept
  rw [ite_eq_left (.inl rfl)]
  unfold leavingScope
  rw [ite_eq_left (by decide)]
  split
  · next i known =>
    have here : i.here = scopeOfPoint f pos 0 := by
      unfold posInfo at known
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp known
      rfl
    refine List.mem_filter.mpr ⟨here ▸ before_point before, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro mem
    obtain ⟨y, _, same⟩ := List.mem_map.mp (List.contains_iff_mem.mp mem)
    exact apart y same.symm
  · exact before

/-- A counted loop's first row declares its captures and its binder, which are in
scope at its header. -/
theorem loop_brings (stands : stmtAt f.body pt.pos = some t) (kind : t.stmt.prod = "for_stmt") (zero : pt.phase = 0)
    (rd : ActReads σ) (fuel : Nat) : AllBring f pt (stmtEdges prm sp src f pt t.stmt rd fuel) := by
  have self := (same_after reads hf stands).1
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at zero stands ⊢
  subst zero
  have quiet : Quiet f ⟨name, pos, 0, caller⟩ :=
    ⟨fun _ fin => by simp [Finishing] at fin, show (0 : Nat) ≠ 12 by decide⟩
  have ne : t.stmt.prod ≠ "let_stmt" := by rw [kind]; decide
  have test : testKind? t.stmt = none := by simp [testKind?, valueForm?, kind]
  have early : (leavePhase 0 ≤ 0) = False := eq_false (by decide)
  intro e he none_
  simp only [stmtEdges, early, test, kind, Option.getD_none, ↓reduceIte] at he
  split at he
  · next one =>
    split at he
    · split at he
      · refine mk_brings_to reads hf (pt := ⟨name, pos, 0, caller⟩) stands (aims_own quiet 2 (by decide))
          (fun _ h => by cases h) (fun r root has => .inr fun a found => ?_) e he none_
        cases found
        rw [stays_here stands]
        refine header_kept stands ne (.inl rfl) ?_
        rcases has with ⟨act, mem, is⟩ | ⟨_, no, _⟩
        · rcases List.mem_append.mp mem with mem | mem
          · exact absurd ⟨act, mem, is⟩ (makes_rootless
              (rootless_append (atom_rootless (by assumption)) (atom_rootless (by assumption))))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
            rcases mem with rfl | rfl | rfl
            · have is : r = _ := is
              rw [is]
              exact RootTypes.capture_scope stands kind (List.mem_cons_of_mem _ List.mem_cons_self)
            · have is : r = _ := is
              rw [is]
              exact RootTypes.capture_scope stands kind List.mem_cons_self
            · have is : r = _ := is
              rw [is]
              exact RootTypes.binder_scope stands self kind one
        · cases no
      · cases he
    · cases he
  · cases he

omit reads hf in
/-- The roots an atomic statement's bindings give are the objects' and the
bindings' own. -/
theorem binds_made {rd : ActReads σ} {tag : Nat → String → String} :
    ∀ (l : List ((Tree × String × String) × Nat)) {acts : List (Act σ)}, stateBinds sp rd tag l = some acts →
      Makes acts r → ∃ y ∈ l, r = referentName y.1.2.2 ∨ r = y.1.2.2
  | [], _, h, made => by
    rw [stateBinds] at h
    obtain rfl := Option.some.inj h
    obtain ⟨_, no, _⟩ := made
    cases no
  | ((target, x, binder), i) :: rest, _, h, made => by
    rw [stateBinds] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨more, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rcases makes_append made with ⟨act, mem, is⟩ | made
    · refine ⟨_, List.mem_cons_self, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact .inl is
      · exact False.elim is
      · exact .inr is
    · obtain ⟨y, mem, is⟩ := binds_made rest hr made
      exact ⟨y, List.mem_cons_of_mem _ mem, is⟩

/-- An atomic statement's first row declares its bindings, which are in scope in
its block. -/
theorem atomic_brings (stands : stmtAt f.body pt.pos = some t) (kind : t.stmt.prod = "atomic_stmt")
    (zero : pt.phase = 0) (rd : ActReads σ) (fuel : Nat) :
    AllBring f pt (stmtEdges prm sp src f pt t.stmt rd fuel) := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at zero stands ⊢
  subst zero
  have quiet : Quiet f ⟨name, pos, 0, caller⟩ :=
    ⟨fun _ fin => by simp [Finishing] at fin, show (0 : Nat) ≠ 12 by decide⟩
  have ne : t.stmt.prod ≠ "let_stmt" := by rw [kind]; decide
  have test : testKind? t.stmt = none := by simp [testKind?, valueForm?, kind]
  have early : (leavePhase 0 ≤ 0) = False := eq_false (by decide)
  intro e he none_
  simp only [stmtEdges, early, test, kind, Option.getD_none, ↓reduceIte] at he
  split at he
  · rename_i b bs handles binds gs entry _ read made guard_ enters
    refine mk_brings_to reads hf (pt := ⟨name, pos, 0, caller⟩) stands
      (fun a found => aims_enter quiet pos 0 a (enters.trans found))
      (fun _ h => by cases h) (fun r root has => .inr fun a found => ?_) e he none_
    cases found
    have stays : throughCompletion f.body pos 0 entry = entry := by
      unfold throughCompletion
      rw [OwedJoins.enter_stays stands enters]
      rfl
    rw [stays]
    obtain ⟨x, binds_, rfl⟩ : ∃ x ∈ bindsIn t 0, r = binderName x (pos ++ [0]) := by
      rcases has with has | ⟨_, no, _⟩
      · rcases makes_append has with has | has
        · rcases makes_append has with has | has
          · exact absurd has (makes_rootless (RootTypes.reads_rootless _ read))
          · obtain ⟨y, mem, is⟩ := binds_made _ made has
            obtain ⟨target, same⟩ := RootTypes.bound_target
              (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))
            rcases is with is | is
            · exact absurd is (RootTypes.binding_no_referent reads hf root _)
            · refine ⟨_, ?_, is.trans same⟩
              unfold bindsIn
              dsimp only
              rw [kind, ite_eq_right (by decide), ite_eq_left (by decide)]
              exact List.mem_map.mpr ⟨_, target, rfl⟩
        · refine absurd has (makes_rootless (Opening.gives_use (Q := Rootless) guard_ ?_))
          split
          · exact gives_map (Q := fun x => Rootless x.1) (fun ⟨_, _⟩ found => expr_rootless found)
              fun ⟨_, _⟩ h => rootless_append h (rootless_one rfl)
          · exact gives_some rootless_nil
      · cases no
    rcases FormsProof.atomic_entered stands kind enters with ⟨j, at_⟩ | at_
    · rw [at_]
      refine first_kept (FormsProof.block_in_roots stands binds_ (List.prefix_append _ _)) fun y same => ?_
      have len := congrArg List.length (binder_same (by simp) (by simp) same).2
      simp at len
    · rw [at_]
      refine header_kept stands ne (.inr rfl) ?_
      unfold scopeOfPoint
      rw [stands]
      dsimp only
      rw [kind, ite_eq_right (by decide), ite_eq_left (by decide)]
      refine List.mem_append_left _ (List.mem_map.mpr ⟨(x, _), List.mem_map.mpr ⟨x, ?_, rfl⟩, rfl⟩)
      exact List.mem_reverse.mpr binds_
  · cases he

/-! ## A statement that moves a part, and a result list -/

/-- The first row of a part move gives roots only to the values it holds. -/
theorem part_named (item : Nat) {rd : ActReads σ} {fuel : Nat} {pos : SPos} {m : PartMove} {nm : String → String}
    {acts : List (Act σ)} (h : partMoveActs rd fuel pos (m.saved (some item)) nm = some acts) (n : RootTypes.Numbered m.held) :
    Named f pt est acts := by
  obtain ⟨holds, held, rfl⟩ := FormsProof.partMoveActs_some h
  refine named_append (fun a mem => ?_) (named_map fun _ _ => trivial)
  obtain ⟨x, there, mem⟩ := List.mem_flatten.mp mem
  refine gives_mapM (P := Named f pt est) _ (fun ⟨z, a⟩ hz => ?_) holds held x there a mem
  have slot : RootTypes.Slot (binderName z pos) := by
    obtain ⟨⟨x, t⟩, mem, eq⟩ := List.mem_map.mp hz
    have same : listedKey item x = z := congrArg Prod.fst eq
    rw [← same]
    exact RootTypes.saved_slot n mem (some item) pos
  unfold FormsProof.heldActs
  dsimp only
  refine gives_bind (gives_any _) fun _ _ => ?_
  exact gives_bind (fun x found => atom_rootless (x := x.2) found) fun ⟨_, _⟩ ha =>
    gives_some (named_append (named_rootless ha)
      (named_cons (fun root => absurd root (RootTypes.slot_no_binding reads hf slot)) named_nil))

/-- The edges of a result list's expressions. -/
theorem list_brings (stands : stmtAt f.body pt.pos = some t) (kind : t.stmt.prod = "return_stmt")
    (twelve : pt.phase ≠ 12) {rd : ActReads σ} {fuel : Nat} {es : List Tree} {i : Nat} {second : Bool}
    (numbered : ∀ e m, es[i]? = some e → partMove? rd.names (.node "return_stmt" [e]) = some m →
      RootTypes.Numbered m.held) :
    AllBring f pt (listEdges prm sp src f pt rd fuel es i second) := by
  have quiet : Quiet f pt := ⟨fun is => by simp [prodAt, stands, kind] at is, twelve⟩
  have no_est : ∀ x ∈ ([] : List String), ¬Own f pt.pos x := fun _ h => by cases h
  have dest : Aims f pt (some ((pt.pos, afterListed es.length i), [])) := aims_own quiet _ (by
    unfold afterListed
    split <;> omega)
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, Named f pt [] leaves → AllBring f pt (value rd e leaves) := by
    intro rd e leaves named
    have made : ∀ acts owns, Named f pt [] acts → AllBring f pt
        (mkEdge f pt [] 0 (some ((pt.pos, afterListed es.length i), [])) (acts ++ leaves) none owns) :=
      fun acts owns h => mk_brings reads hf stands dest no_est (named_append h named) fun _ e => by cases e
    simp only [value]
    split
    · split
      · next called =>
        exact mk_brings reads hf stands dest no_est (named_rootless (Opening.call_rootless called))
          fun _ eq => by cases eq; exact named
      · exact bring_nil
    · split
      · next atom _ =>
        exact bring_map (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (made _ _ (named_append (named_rootless (atom_rootless atom))
          (named_cons trivial named_nil)))
      · exact bring_nil
    · exact bring_nil
    · split
      · next found => exact made _ _ (named_rootless (expr_rootless found))
      · exact bring_nil
  split
  · exact bring_nil
  · next e at_ =>
    dsimp only [listedItem, ListedItem.resume]
    split
    · exact hValue _ _ _ named_nil
    · next m moves =>
      split
      · exact hValue _ _ _ (named_map fun _ _ => trivial)
      · split
        · next made =>
          exact mk_brings reads hf stands (aims_own quiet _ (by omega)) no_est
            (part_named reads hf i (m := m) made (numbered e m at_ moves)) fun _ e => by cases e
        · exact bring_nil

/-- The second row of a binding that starts a call is one of a binding that
starts a call. -/
theorem moved_starts (accepts : sourceRejections prm src ty = []) (stands : stmtAt f.body pt.pos = some t)
    {scope : List (String × String)} {m : PartMove} (moves : partMove? scope t.stmt = some m)
    (start : (spawnBinding? m.stmt).isSome = true) : (spawnBinding? t).isSome = true := by
  have bare : m.stmt.stmt = m.stmt := RootTypes.stmt_same (by
    rw [partMove_prod moves]
    exact RootTypes.stmt_bare_at reads hf stands)
  obtain ⟨⟨x, ck⟩, start⟩ := Option.isSome_iff_exists.mp start
  obtain ⟨a, y, b, c, shape, _, _, marked⟩ := SourceStarts.binding_shape start
  rw [bare] at shape
  exact (SourceStarts.let_start (ty := ty) (rhs := .node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf c])
    (e := .node "expr" [.node "call" ck]) (ck := ck) accepts hf stands (.inr ⟨m, moves, rfl⟩)
    (by rw [shape]; rfl) (by rw [shape]; simp [SourceStarts.letCall, Tree.kids, Tree.prod])
    (by simp [Tree.kids, Tree.prod]) (by simp [spawnCall?, Tree.kids, marked])).1

/-- Every edge of the symbolic code brings on each root its source keeps and each
its acts make: the root leaves or its target keeps it. -/
theorem symEdges_brings (accepts : sourceRejections prm src ty = []) (pt : SourcePt) :
    AllBring f pt (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact bring_nil
  next s0 stands =>
  dsimp only
  split
  · next es i second stage =>
    obtain ⟨kind, at_, _⟩ := RootTypes.stage_return stage
    refine list_brings reads hf stands kind (by omega) fun e m he moves => ?_
    refine RootTypes.held_numbered (prm := prm) reads hf (pos := pt.pos) (phase := pt.phase) (m := m) ?_
    unfold heldMoves
    rw [stands]
    dsimp only
    rw [stage]
    dsimp only
    simp only [he, Option.bind_some, listedItem, moves]
    exact List.mem_singleton_self _
  have self := (same_after reads hf stands).1
  have again : spawnBinding? s0.stmt = spawnBinding? s0 := by
    unfold spawnBinding?
    rw [self]
  split
  · by_cases loop : pt.phase = 0 ∧ s0.stmt.prod = "for_stmt"
    · exact loop_brings reads hf stands loop.2 loop.1 _ _
    by_cases atomic : pt.phase = 0 ∧ s0.stmt.prod = "atomic_stmt"
    · exact atomic_brings reads hf stands atomic.2 atomic.1 _ _
    exact row_brings reads hf stands self rfl id (fun h => again ▸ h)
      (fun zero => ⟨fun is => loop ⟨zero, is⟩, fun is => atomic ⟨zero, is⟩⟩) _ _
  next m chosen =>
  have moves := statementMove_some chosen
  have prod := partMove_prod moves
  have bare : m.stmt.stmt = m.stmt := RootTypes.stmt_same (by
    rw [prod]
    exact RootTypes.stmt_bare_at reads hf stands)
  have rows := SourceStarts.moved_rows moves
  have later : m.stmt.prod ≠ "for_stmt" ∧ m.stmt.prod ≠ "atomic_stmt" := by
    rw [prod]
    constructor <;>
    · intro is
      exact rows (by simp [rowExprs, is])
  have second : ∀ (pt' : SourcePt), pt'.pos = pt.pos → ∀ rd fuel,
      AllBring f pt' (stmtEdges prm sp src f pt' m.stmt rd fuel) := fun pt' here rd fuel =>
    row_brings reads hf (here ▸ stands) bare prod (moved_form moves)
      (moved_starts reads hf (pt := pt) accepts stands moves) (fun _ => later) rd fuel
  split
  · next zero =>
    have zero : pt.phase = 0 := beq_iff_eq.mp zero
    split
    · next gives =>
      intro e he _
      obtain rfl := List.mem_singleton.mp he
      refine ⟨_, [], (List.append_nil _).symm, fun r root has => .inr ?_⟩
      have n := (RootTypes.partMove_restored moves fun _ h =>
        RootTypes.row_written (RootTypes.root_of (RootTypes.stmt_derived reads hf stands)) h).1
      show Kept f pt.pos afterPartMove r
      unfold Kept
      rw [ite_eq_left (.inr rfl)]
      rcases has with kept | made | ⟨_, no, _⟩
      · unfold Kept at kept
        rwa [ite_eq_left (.inl zero)] at kept
      · exfalso
        obtain ⟨act, mem, is⟩ := made
        obtain ⟨holds, held, eq⟩ := FormsProof.partMoveActs_some gives
        rw [eq] at mem
        rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨x, there, mem⟩ := List.mem_flatten.mp mem
          have slots := gives_mapM (P := fun acts : List (Act σ) => ∀ a ∈ acts, Roots a r → RootTypes.Slot r) _
            (fun ⟨z, a⟩ hz => by
              obtain ⟨i, at_⟩ := List.getElem?_of_mem hz
              unfold FormsProof.heldActs
              dsimp only
              refine gives_bind (gives_any _) fun _ _ => ?_
              refine gives_bind (fun x found => atom_rootless (x := x.2) found) fun ⟨_, _⟩ ha =>
                gives_some fun a mem is => ?_
              rcases List.mem_append.mp mem with mem | mem
              · exact absurd ⟨a, mem, is⟩ (makes_rootless ha)
              · obtain rfl := List.mem_singleton.mp mem
                have is : r = binderName z pt.pos := is
                exact ⟨(i, none), pt.pos, is.trans (congrArg (binderName · pt.pos) (n i (z, _) at_))⟩)
            holds held x there act mem is
          exact RootTypes.slot_no_binding reads hf slots root
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
          exact is
      · cases no
    · exact bring_nil
  split
  · next eleven =>
    have eleven : pt.phase = afterPartMove := beq_iff_eq.mp eleven
    have same : ∀ r, Kept f pt.pos pt.phase r → Kept f pt.pos 0 r := fun r kept => by
      unfold Kept at kept ⊢
      rw [ite_eq_left (.inr eleven)] at kept
      rwa [ite_eq_left (.inl rfl)]
    intro e he none_
    obtain ⟨e0, mem, rfl⟩ := List.mem_map.mp he
    have at_ : e0.exit = none := by
      split at none_ <;> exact none_
    obtain ⟨core, left, acts, brings⟩ := second { pt with phase := 0 } rfl _ _ e0 mem at_
    have ends : ∀ held : List (String × String), core ++ leaving left ++ held.map (fun (_, r) => Act.leave (σ := σ) r) =
        core ++ leaving (left ++ held.map (·.2)) := by
      intro held
      simp [leaving, Function.comp_def]
    cases called : e0.call with
    | none =>
      rw [called] at acts
      dsimp only at acts ⊢
      refine ⟨core, left ++ (if e0.dst.phase == 16 then [] else m.names pt.pos).map (·.2), ?_, fun r root has => ?_⟩
      · show e0.acts ++ _ = _
        rw [acts]
        exact ends _
      · refine (brings r root ?_).imp_left (List.mem_append_left _)
        rcases has with kept | made | ⟨_, no, _⟩
        · exact .inl (same r kept)
        · refine .inr (.inl ((makes_append made).resolve_right ?_))
          rintro ⟨_, mem, is⟩
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
          exact is
        · cases no
    | some c =>
      rw [called] at acts
      dsimp only at acts ⊢
      refine ⟨core, left ++ (m.names pt.pos).map (·.2), ?_, fun r root has => ?_⟩
      · show c.after ++ _ = _
        rw [acts]
        exact ends _
      · refine (brings r root ?_).imp_left (List.mem_append_left _)
        rcases has with kept | made | ⟨_, same', made⟩
        · exact .inl (same r kept)
        · exact .inr (.inl made)
        · cases same'
          refine .inr (.inr ⟨c, called, (makes_append made).resolve_right ?_⟩)
          rintro ⟨_, mem, is⟩
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
          exact is
  · exact second pt rfl _ _

/-! ## The walk over a function's code -/

open Classical in
/-- The bindings an edge's target does not keep. -/
noncomputable def goneOf (f : SourceFn) (e : SymEdge σ) : List String :=
  (bindingRoots f).filter fun r => decide ¬Kept f e.dst.pos e.dst.phase r

omit reads hf in
open Classical in
theorem gone_iff {e : SymEdge σ} : r ∈ goneOf f e ↔ r ∈ bindingRoots f ∧ ¬Kept f e.dst.pos e.dst.phase r := by
  unfold goneOf
  rw [List.mem_filter, decide_eq_true_iff]

omit reads hf in
theorem gives_roots {act : Act σ} {st : State σ} {ty : σ.Ty} (h : RootTypes.Gives st act r ty) : Roots act r := by
  cases act <;> first
    | exact h.1
    | exact h
    | exact False.elim h

omit reads hf in
/-- Acts that bring on the roots `D` keeps let every other one leave. -/
theorem does_bring (laws : StateLaws σ) {passes : Prop} {W : String → σ.Ty → Prop} {gone0 gone : List String}
    {Q : State σ → Prop} {s : State σ} {acts : List (Act σ)} {P D : String → Prop}
    (old : RootTypes.Does passes W gone0 Q s acts) (w : StateProof.Extend.WF s)
    (typed : ∀ r ty, s.rootTyOf r = some ty → r ∈ bindingRoots f → P r)
    (brings : ∃ core left, acts = core ++ leaving left ∧
      ∀ r ∈ bindingRoots f, P r ∨ Makes acts r → r ∈ left ∨ D r)
    (gone_ : ∀ r ∈ gone, r ∈ bindingRoots f ∧ ¬D r) :
    RootTypes.Does passes (fun _ _ => True) gone (fun _ => True) s acts := by
  obtain ⟨core, left, eq, each⟩ := brings
  have rooted : ∀ core' rest', acts = core' ++ rest' → s.actsFormed core' = true → ∀ r ∈ gone,
      r ∈ left ∨ (s.applyAll core').rootTyOf r = none := by
    intro core' rest' split_ formed r mem
    obtain ⟨root, off⟩ := gone_ r mem
    cases has : (s.applyAll core').rootTyOf r with
    | none => exact .inr rfl
    | some ty =>
      refine .inl ((each r root ?_).resolve_right off)
      refine Typed.applyAll laws (want := fun r _ => r ∈ bindingRoots f → P r ∨ Makes acts r) w formed ?_
        (fun r ty h root => .inl (typed r ty h root)) r ty has root
      exact AtomicPoints.wanted_of (fun act inside _ r _ g _ => .inr
        ⟨act, by rw [split_]; exact List.mem_append_left _ inside, gives_roots g⟩) s
  by_cases p : passes
  · obtain ⟨core', rest', eq', plain, _⟩ := old
    refine ⟨core', rest', eq', plain, fun formed =>
      ⟨AtomicPoints.wanted_of (fun _ _ _ _ _ _ => trivial) s, fun r mem => ?_, trivial⟩⟩
    refine (rooted core' _ eq' formed r mem).imp_left fun leaves => ?_
    have inside : Act.leave (σ := σ) r ∈ acts := by
      rw [eq]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨r, leaves, rfl⟩)
    rw [eq'] at inside
    rcases List.mem_append.mp inside with no | inside
    · have := plain p _ no
      cases this
    · obtain ⟨_, there, same⟩ := List.mem_map.mp inside
      cases same
      exact there
  · exact ⟨core, left, eq, fun h => absurd h p, fun formed =>
      ⟨AtomicPoints.wanted_of (fun _ _ _ _ _ _ => trivial) s, rooted core _ eq formed, trivial⟩⟩

omit reads hf in
/-- The point after a loop's header is one point. -/
theorem header_one {body : List Tree} {p p' q : SPos} {ph ph' : Nat} (h : entryLoop body p ph = some q)
    (h' : entryLoop body p' ph' = some q) : p = p' ∧ ph = ph' := by
  have clash : ∀ {a b : String}, prodAt body q = some a → prodAt body q = some b → a ≠ b → False :=
    fun x y ne => ne (Option.some.inj (x.symm.trans y))
  rcases entryLoop_cases h with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl, none_⟩ | ⟨ss, j, k, block, first, rfl, rfl⟩ <;>
    rcases entryLoop_cases h' with ⟨k', e, e'⟩ | ⟨k', e, e', none'⟩ | ⟨ss', j', k', block', first', e, e'⟩
  · exact ⟨e.symm, e'.symm⟩
  · exact (clash k k' (by decide)).elim
  · exact (clash k k' (by decide)).elim
  · exact (clash k k' (by decide)).elim
  · exact ⟨e.symm, e'.symm⟩
  · rw [block', Option.bind_some, first'] at none_
    cases none_
  · exact (clash k k' (by decide)).elim
  · rw [block, Option.bind_some, first] at none'
    cases none'
  · cases block.symm.trans block'
    cases first.symm.trans first'
    exact ⟨e.symm, e'.symm⟩

variable {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} {c : SrcCode σ}
  {derives : State σ → Obligation → Bool}

/-- The walk over a function's code keeps each binding's root to the points where the
binding is in scope. -/
theorem scope_walk (laws : StateLaws σ) (accepts : sourceRejections prm src ty = [])
    (entry : sp.entry f = some sig) (formed : sig.formed = true)
    (O : WalkOk prm sp src f settled sig c derives (Want prm sp src f) (Want prm sp src f) (fun _ => Clean prm sp src f)
      (Reached prm sp src f) (fun e => goneOn prm src f e e.src.pos e.src.phase))
    (known : ∀ e ∈ liveEdges prm sp src f, ∀ st, stateAt c derives (SPt.of e.src) = some st →
      At (Want prm sp src f) (Reached prm sp src f) e.src.pos e.src.phase st) :
    WalkOk prm sp src f settled sig c derives (fun pos phase r _ => r ∈ bindingRoots f → Kept f pos phase r)
      (fun _ _ _ _ => True)
      (fun q r _ => r ∈ bindingRoots f → (q = [] → Kept f (entryOf f).pos (entryOf f).phase r) ∧
        ∀ e ∈ liveEdges prm sp src f, Formed.headerOf e.passed = some q → Kept f e.dst.pos e.dst.phase r)
      (fun _ _ _ => True) (goneOf f) := by
  have loops : ∀ e ∈ liveEdges prm sp src f, ∀ q, Formed.headerOf e.passed = some q →
      entryLoop f.body e.dst.pos e.dst.phase = some q := fun e he q headed =>
    (live_arrives prm sp src f e he).1.1.symm.trans headed
  have inner : ∀ e ∈ liveEdges prm sp src f, Formed.headerOf e.passed ≠ some [] := fun e he headed => by
    rcases header_kind (loops e he [] headed) with no | no <;> cases no
  refine { cleanEntry := fun r ty h root => (h root).1 rfl
           cleanHead := fun e he q headed r ty h root => (h root).2 e he headed
           wantWay := fun _ _ _ _ _ => trivial
           stable := fun _ _ => RootTypes.stable_true
           entry := fun r ty h root => ⟨fun _ => ?_, fun e he headed => absurd headed (inner e he)⟩
           resFirst := fun _ => trivial
           resHeader := fun _ _ _ _ => trivial
           resJoin := fun _ _ _ _ _ _ _ => trivial
           edge := fun e he st hst at_ => ?_
           left := fun e he r ty _ off => ?_
           binder := fun e he q o b own headed opened counted => ?_ }
  · obtain ⟨p, hp, h⟩ := RootTypes.rootTyOf_entry laws formed h
    have param : p.1 ∈ f.params := by
      obtain ⟨sig', entry', _, names, _⟩ := reads.entry f hf
      rw [entry] at entry'
      cases entry'
      rw [← names]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    rcases h with ⟨rfl, _⟩ | ⟨_, same, _⟩
    · rw [entry_phase]
      exact first_kept ((KnownReferents.before_iff (fun ⟨x, q, e⟩ => RootTypes.param_binder reads hf param x q e)
        f _).mpr param) fun y => RootTypes.param_binder reads hf param y _
    · exact absurd same (RootTypes.binding_no_referent reads hf root _)
  · have old := O.edge e he st hst (known e he st hst)
    obtain ⟨core, left, acts, brings⟩ := symEdges_brings reads hf accepts e.src e (live_at _ _ _ _ he).1 (live_edge he).2
    refine ⟨fun called => ?_, fun _ _ _ => AtomicPoints.wanted_of (fun _ _ _ _ _ _ => trivial) _,
      fun call called hf' hi => ?_⟩
    · rw [called] at acts
      refine does_bring laws (P := Kept f e.src.pos e.src.phase) (old.acts called) at_.wf at_.typed
        ⟨core, left, acts, fun r root has => brings r root ?_⟩ fun r mem => gone_iff.mp mem
      exact has.imp_right .inl
    · rw [called] at acts
      have w := applyAll_wf laws at_.wf hf'
      refine does_bring laws (P := fun r => Kept f e.src.pos e.src.phase r ∨ Makes e.acts r)
        (old.after call called hf' hi) (RootTypes.call_typed laws at_.wf (known e he st hst).typed hf'
          (old.before call called hf') hi).1 (fun r ty has root => ?_)
        ⟨core, left, acts, fun r root has => brings r root ?_⟩ fun r mem => gone_iff.mp mem
      · rw [RootTypes.rootTyOf_call laws w hi] at has
        exact Typed.applyAll laws (want := fun r _ => r ∈ bindingRoots f →
          Kept f e.src.pos e.src.phase r ∨ Makes e.acts r) at_.wf hf'
          (AtomicPoints.wanted_of (fun act inside _ r _ g _ => .inr ⟨act, inside, gives_roots g⟩) st)
          (fun r ty h root => .inl (at_.typed r ty h root)) r ty has root
      · rcases has with (kept | made) | made
        · exact .inl kept
        · exact .inr (.inl made)
        · exact .inr (.inr ⟨call, called, made⟩)
  · have kept : r ∈ bindingRoots f → Kept f e.dst.pos e.dst.phase r := fun root =>
      Classical.byContradiction fun no => off (gone_iff.mpr ⟨root, no⟩)
    refine ⟨kept, fun q headed root => ⟨fun top => ?_, fun e' he' headed' => ?_⟩⟩
    · rw [top] at headed
      exact absurd headed (inner e he)
    · obtain ⟨pos, phase⟩ := header_one (loops e he q headed) (loops e' he' q headed')
      rw [← pos, ← phase]
      exact kept root
  · obtain ⟨called, passes, has⟩ := O.binder e he q o b own headed opened counted
    exact ⟨called, passes, fun st hst _ hf => has st hst (known e he st hst) hf⟩

end Source

/-! ## The program's code -/

/-- A binding whose root a state of an accepted program's symbolic code has is one
its point keeps. -/
theorem root_kept (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {f : SourceFn} (hf : f ∈ (R.source src).fns) {pt : SourcePt}
    (fn : pt.fn = f.name) (caller : pt.caller = none) {st : State (R.setting src)}
    (state : stateAt (R.symbolic src) (R.derives src) (SPt.of pt) = some st) {r ver : String}
    (has : st.rootVer r = some ver) (root : r ∈ bindingRoots f) : Kept f pt.pos pt.phase r := by
  obtain ⟨settled, sig, entry, counts, P, _⟩ := part_placed R src accepts reads laws hf
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
  have O := walk_ok (c := R.symbolic src) (derives := R.derives src) reads laws hf map entry (entry_formed P entry)
    counts
  have known : ∀ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f, ∀ st,
      stateAt (R.symbolic src) (R.derives src) (SPt.of e.src) = some st →
      At (Want (R.params src) (R.stateParams src) (R.source src) f)
        (Reached (R.params src) (R.stateParams src) (R.source src) f) e.src.pos e.src.phase st := by
    intro e he st hst
    obtain ⟨_, efn, ecaller⟩ := live_at _ _ _ _ he
    rw [SPt.of_plain ecaller] at hst
    exact (base_all laws P entry O _ st hst efn).1 (.inl tagClass_empty) st hst
  have W := scope_walk reads hf laws accepts.contexts entry (entry_formed P entry) O known
  rw [SPt.of_plain caller] at state
  have at_ := (base_all laws P entry W _ st state fn).1 (.inl tagClass_empty) st state
  obtain ⟨ty, ht⟩ := Writes.version_typed at_.wf has
  exact at_.typed r ty (RootTypes.rootTyOf_some has ht) root

#print axioms root_kept

end Kernel.DescribeProof.ScopeRoots
