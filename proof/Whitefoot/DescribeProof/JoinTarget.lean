module

public import Whitefoot.DescribeProof.JoinEdges
public import Whitefoot.DescribeProof.Formed.Targets

/-!
# The successor of a waiting join (part L8, #2187)

Several starts can have one join site. Their phase-five points have the
scope of that site, as does phase six of the last one. Each edge takes
one result and leaves no scope, even inside an atomic statement.
-/

@[expose] public section


namespace Kernel.DescribeProof.JoinEdges

open _root_.Kernel.DescribeProof.Formed SourceStarts

variable {f : SourceFn} {pos : SPos} {t : Tree} {x : String} {ck : List Tree} {ss : List Tree}

private theorem join_info (at_ : stmtAt f.body pos = some t) (binds : spawnBinding? t = some (x, ck)) :
    ∃ pi, posInfo f pos = some pi ∧ pi.stmt = t.stmt ∧ pi.site = siteScope f pos x ∧
      pi.scope = scopeAt f pos := by
  obtain ⟨a, y, b, c, shape, rfl, form, marked⟩ := binding_shape binds
  rw [shape] at form
  unfold posInfo
  rw [at_]
  refine ⟨_, rfl, rfl, ?_, rfl⟩
  simp only [shape, letCall_binding form marked]

private theorem join_scope (at_ : stmtAt f.body pos = some t) (binds : spawnBinding? t = some (x, ck))
    {phase : Nat} (phase_ : phase = 5 ∨ phase = 6) :
    pointScopeBy posInfo f pos phase = siteScope f pos x := by
  obtain ⟨pi, info, _, site, _⟩ := join_info at_ binds
  rcases phase_ with rfl | rfl <;> simp [pointScopeBy, info, site, leavePhase]

private theorem none_leave (at_ : stmtAt f.body pos = some t) (binds : spawnBinding? t = some (x, ck))
    {q : SPos} {phase : Nat} (phase_ : phase = 5 ∨ phase = 6)
    (same : pointScopeBy posInfo f q phase = siteScope f pos x) :
    leavingRootsBy posInfo f pos 5 q phase = [] := by
  obtain ⟨pi, info, stmt, _, _⟩ := join_info at_ binds
  have kind := spawnBinding_prod binds
  have value : valueForm? t.stmt = none := by
    obtain ⟨a, y, b, c, shape, _⟩ := binding_shape binds
    simp [shape, letCall, valueForm?, Tree.prod, Tree.kids]
  have here := join_scope at_ binds (phase := 5) (.inl rfl)
  have zero : (phase == 0) = false := beq_false_of_ne (by omega)
  have end_ : (phase == 12) = false := beq_false_of_ne (by omega)
  unfold leavingRootsBy
  simp [info, stmt, kind, value, leavePhase, zero, end_, here, same]

/-- Both destinations of phase five are in the block of the start and
at the join site of the start. -/
theorem chain_scope (at_ : stmtAt f.body pos = some t) (binds : spawnBinding? t = some (x, ck))
    (block : blockAt f.body pos.dropLast = some ss) :
    let q := chainAfter pos (dueFrom f pos ss x)
    throughCompletion f.body pos 5 q = q ∧ leavingRootsBy posInfo f pos 5 q.1.1 q.1.2 = [] ∧ q.2 = [] := by
  have last : throughCompletion f.body pos 5 ((pos, 6), []) = ((pos, 6), []) ∧
      leavingRootsBy posInfo f pos 5 pos 6 = [] :=
    ⟨stays_here at_, none_leave at_ binds (.inr rfl) (join_scope at_ binds (.inr rfl))⟩
  dsimp only
  match chain : dueFrom f pos ss x with
  | [] | [_] => exact ⟨last.1, last.2, rfl⟩
  | i :: j :: rest =>
    have odd := stmtAt_length _ _ _ at_
    have even : pos.dropLast.length % 2 = 0 := by rw [List.length_dropLast]; omega
    have len : (pos.dropLast ++ [j]).length = pos.length := by
      rw [List.length_append, List.length_singleton, List.length_dropLast]
      omega
    let key := siteKey ss (joinSiteOf f.body pos.dropLast ss (pos.getLast?.getD 0) x)
    have mem : j ∈ joinsAt f.body pos.dropLast ss key := by
      have split := List.takeWhile_append_dropWhile (p := (· != pos.getLast?.getD 0))
        (l := joinsAt f.body pos.dropLast ss key)
      rw [← split]
      exact List.mem_append_right _ (show j ∈ dueFrom f pos ss x by simp [chain])
    obtain ⟨u, y, ks, atJ, bindsJ, joined⟩ := mem_joinsAt mem
    have there : stmtAt f.body (pos.dropLast ++ [j]) = some u := by
      rw [stmtAt_snoc _ _ _ even, block]
      simpa using atJ
    have scope : siteScope f (pos.dropLast ++ [j]) y = siteScope f pos x := by
      unfold siteScope
      simp only [List.dropLast_concat, List.getLast?_concat, Option.getD_some, block, joined, key]
    exact ⟨stays_in_block at_ (by rw [List.dropLast_concat]) len,
      none_leave at_ binds (.inl rfl) ((join_scope there bindsJ (.inl rfl)).trans scope), rfl⟩

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {name : String} {act : ActId} {e : SymEdge σ}

private theorem chain_row {pi : PosInfo} (kind : pi.stmt.prod = "let_stmt")
    (own : spawnBinding? pi.stmt = some (x, ck)) (block : blockAt f.body pos.dropLast = some ss) :
    let q := chainAfter pos (dueFrom f pos ss x)
    stmtRow (fun p _ => p) prm src posInfo ⟨name, pos, 5, none⟩ act f pi =
      .finish (.joinOne (.binding act (binderName x pos)) ⟨name, q.1.1, q.1.2, none⟩) := by
  simp only [stmtRow, early5, kind, own, block, ↓reduceIte]
  simp only [chainAfter, dueFrom]
  generalize (joinsAt f.body pos.dropLast ss
    (siteKey ss (joinSiteOf f.body pos.dropLast ss (pos.getLast?.getD 0) x))).dropWhile
    (· != pos.getLast?.getD 0) = chain
  match chain with
  | [] | [_] | _ :: _ :: _ => rfl

/-- The row joins at the binding of the declaration on the edge, then
resumes exactly at the destination of the edge. -/
def TakesOne (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (act : ActId)
    (pos : SPos) (x : String) (row : Row SourcePt) (e : SymEdge σ) : Prop :=
  row = .finish (.joinOne (.binding act (binderName x pos)) e.dst) ∧
  (e.dst.phase = 5 ∨ e.dst.phase = 6) ∧ e.exit = none ∧ e.acts = [] ∧ e.passed = [] ∧
  ∃ info ver caller rd fuel expr launch r s acts,
    e.call = some { info, after := [.declare x (binderName x pos) info.result ver] } ∧
    startCall prm sp src caller rd fuel expr launch r s = some (acts, info)

private theorem stmt_takes {pi : PosInfo} {a y b c : Tok} {kids : List Tree} {rd : ActReads σ} {fuel : Nat}
    (at_ : stmtAt f.body pos = some t) (binds : spawnBinding? t = some (y.text, ck))
    (stmt : pi.stmt = letCall a y b kids c) (form : formOf (letCall a y b kids c) = none)
    (marked : hasLeaf kids "spawn" = true)
    (he : e ∈ stmtEdges prm sp src f ⟨name, pos, 5, none⟩ (letCall a y b kids c) rd fuel) :
    TakesOne prm sp src act pos y.text
      (stmtRow (fun p _ => p) prm src posInfo ⟨name, pos, 5, none⟩ act f pi) e := by
  obtain ⟨ss, acts, info, r, s, ver, block, started, mem⟩ := join_step form marked he
  have row := chain_row (prm := prm) (src := src) (act := act) (name := name) (pi := pi)
    (by rw [stmt]; rfl) (stmt.symm ▸ letCall_binding form marked) block
  obtain ⟨stays, leaves, passed⟩ := chain_scope at_ binds block
  unfold mkEdge at mem
  simp only [Option.map_some, stays, Option.toList_some, List.mem_map, List.mem_singleton] at mem
  have phases : (chainAfter pos (dueFrom f pos ss y.text)).1.2 = 5 ∨
      (chainAfter pos (dueFrom f pos ss y.text)).1.2 = 6 := by
    generalize dueFrom f pos ss y.text = chain
    match chain with
    | _ :: _ :: _ => exact .inl rfl
    | [] | [_] => exact .inr rfl
  generalize chainAfter pos (dueFrom f pos ss y.text) = q at mem row leaves passed phases
  obtain ⟨⟨to, ph⟩, ps⟩ := q
  obtain ⟨_, rfl, rfl⟩ := mem
  refine ⟨row, phases, rfl, rfl, passed, info, ver, f.name, rd, fuel, _, _, r, s, acts, ?_, started⟩
  simp only [leaves, List.map_nil, List.append_nil]

/-- Moving part of an argument changes the expression that names the
started call. Its binding and the rest of the join chain are the same. -/
theorem takes_one {p : SourcePt} (caller : p.caller = none) (five : p.phase = 5)
    (fn : src.fn? p.fn = some f) (at_ : stmtAt f.body p.pos = some t) (binds : spawnBinding? t = some (x, ck))
    (he : e ∈ symEdgesOf prm sp src f p) :
    TakesOne prm sp src act p.pos x (sourceRowOf prm src posInfo p act) e := by
  obtain ⟨name, pos, phase, origin⟩ := p
  dsimp only at caller five fn at_ ⊢
  subst origin phase
  obtain ⟨pi, info, stmt, _, scope⟩ := join_info at_ binds
  have stage : ∀ n, listStage? prm src n t.stmt 5 = none := fun n => by
    simp [listStage?, stagedList?, spawnBinding_prod binds]
  unfold symEdgesOf at he
  unfold sourceRowOf sourceRowWith
  have ordinary : ∀ n, statementMove? prm src n (scopeAt f pos) t.stmt = partMove? (scopeAt f pos) t.stmt :=
    fun n => by simp [statementMove?, stagedList?, spawnBinding_prod binds]
  simp only [fn, info, stmt, scope, stage, ordinary]
  simp only [at_, stage, ordinary] at he
  cases moved : partMove? (scopeAt f pos) t.stmt with
  | none =>
    obtain ⟨a, y, b, c, shape, rfl, form, marked⟩ := binding_shape binds
    rw [shape] at form
    simp only [moved] at he
    rw [shape] at he
    exact stmt_takes at_ binds (stmt.trans shape) form marked he
  | some m =>
    obtain ⟨a, y, b, c, kids, shape, rfl, form, _, marked⟩ := moved_binding binds moved
    rw [shape] at form
    simp only [moved, show ((5 : Nat) == 0) = false by decide,
      show ((5 : Nat) == afterPartMove) = false by decide, Bool.false_eq_true, ↓reduceIte] at he
    rw [shape] at he
    exact stmt_takes (pi := { pi with stmt := m.stmt, scope := m.names pos ++ pi.scope })
      at_ binds shape form marked he

end Kernel.DescribeProof.JoinEdges
