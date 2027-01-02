module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
public import Whitefoot.DescribeProof.RootTypes.Proved
public import Whitefoot.DescribeProof.SiteResume
public import Whitefoot.DescribeProof.StartsPrecede
public import Whitefoot.SourceStarts

/-!
# The start a join's edge belongs to (part L8, #2187)

The symbolic code gives a binding statement's starting call twice: at the start,
whose acts evaluate its arguments, and at the join, phase 5 of the same
statement, which takes the names the start gave them [WAIT-3, CALL-6]. So the
code has a start at the point where the statement's row starts the call, with
the callee and the names of the arguments of the join (`join_start`).

A binding's name has its statement's position in it, and no two positions are
written alike (`position_injective`), so the place a start's result goes to
tells which statement started the call.
-/

@[expose] public section


namespace Kernel

/-! ## The text of a position -/

namespace DescribeProof.JoinEdges

open StateProof.CallReads (digits_sep digits_of digits_inj)

/-- What a list's text has after its first number. -/
def restText : List Nat → List Char
  | [] => []
  | x :: l => ',' :: ' ' :: ((toString x).toList ++ restText l)

theorem fold_text : ∀ (l : List Nat) (s : String),
    (l.foldl (fun l r => l ++ ", " ++ toString r) s).toList = s.toList ++ restText l
  | [], s => by simp [restText]
  | x :: l, s => by
    rw [List.foldl_cons, fold_text l, String.toList_append, String.toList_append,
      show ", ".toList = [',', ' '] by decide]
    simp [restText]

theorem position_text (x : Nat) (l : List Nat) :
    (toString (x :: l : SPos)).toList = '[' :: ((toString x).toList ++ (restText l ++ [']'])) := by
  show (List.toString (x :: l)).toList = _
  cases l with
  | nil =>
    rw [show List.toString [x] = "[" ++ toString x ++ "]" from rfl, String.toList_append, String.toList_append,
      show "[".toList = ['['] by decide, show "]".toList = [']'] by decide]
    simp [restText]
  | cons y rest =>
    have shape : (List.toString (x :: y :: rest)).toList =
        (List.foldl (fun l r => l ++ ", " ++ toString r) ("[" ++ toString x) (y :: rest)).toList ++ [']'] := by
      simp only [List.toString, String.toList_push]
    rw [shape, fold_text, String.toList_append, show "[".toList = ['['] by decide]
    simp

/-- What follows a number in a position's text begins with no digit. -/
theorem rest_begins (l : List Nat) : ∃ c r, restText l ++ [']'] = c :: r ∧ c.isDigit = false := by
  cases l with
  | nil => exact ⟨']', [], rfl, by decide⟩
  | cons x l => exact ⟨',', _, rfl, by decide⟩

theorem rest_injective : ∀ (l l' : List Nat), restText l ++ [']'] = restText l' ++ [']'] → l = l'
  | [], [], _ => rfl
  | [], y :: l', h => absurd (List.cons.inj (show ']' :: [] = ',' :: _ from h)).1 (by decide)
  | x :: l, [], h => absurd (List.cons.inj (show ',' :: _ = ']' :: [] from h)).1 (by decide)
  | x :: l, y :: l', h => by
    have h : (toString x).toList ++ (restText l ++ [']']) = (toString y).toList ++ (restText l' ++ [']']) := by
      have h := h
      simp only [restText, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      exact h
    obtain ⟨c, r, eq, off⟩ := rest_begins l
    obtain ⟨c', r', eq', off'⟩ := rest_begins l'
    rw [eq, eq'] at h
    obtain ⟨number, head, rest⟩ := digits_sep _ _ (digits_of x) (digits_of y) off off' h
    rw [digits_inj number, rest_injective l l' (by rw [eq, eq', head, rest])]

/-- No two statements' positions are written alike. -/
theorem position_injective {p q : SPos} (hp : p ≠ []) (hq : q ≠ [])
    (h : (toString p).toList = (toString q).toList) : p = q := by
  match p, q, hp, hq, h with
  | [], _, hp, _, _ => exact absurd rfl hp
  | _ :: _, [], _, hq, _ => exact absurd rfl hq
  | x :: l, y :: l', _, _, h =>
    rw [position_text, position_text] at h
    have h := (List.cons.inj h).2
    obtain ⟨c, r, eq, off⟩ := rest_begins l
    obtain ⟨c', r', eq', off'⟩ := rest_begins l'
    rw [eq, eq'] at h
    obtain ⟨number, head, rest⟩ := digits_sep _ _ (digits_of x) (digits_of y) off off' h
    rw [digits_inj number, rest_injective l l' (by rw [eq, eq', head, rest])]

/-- A binding's name has its statement's position. -/
theorem binder_position {x y : String} {p q : SPos} (hp : p ≠ []) (hq : q ≠ [])
    (h : binderName x p = binderName y q) : p = q := by
  obtain rfl := RootTypes.binder_name h
  have h := congrArg String.toList h
  rw [RootTypes.binder_chars, RootTypes.binder_chars] at h
  exact position_injective hp hq (List.cons.inj (List.append_cancel_left h)).2

/-! ## The edges of a binding statement of a starting call -/

open _root_.Kernel.DescribeProof.Formed SourceStarts

section Function

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String} {r s r' s' : String}
  {acts : List (Act σ)} {info : CallInfo σ} {t : Tree}

/-- What a declared call is given is the same under other names of its result
and its site. -/
theorem info_same (h : callInfoOf rd fuel dc nm r s = some (acts, info)) :
    callInfoOf rd fuel dc nm r' s' = some (acts, { info with result := r', site := s' }) := by
  unfold callInfoOf callInfoBy at h ⊢
  obtain ⟨parts, all, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  exact Option.map_eq_some_iff.2 ⟨parts, all, rfl⟩

theorem start_same {fn : String} (h : startCall prm sp src fn rd fuel t nm r s = some (acts, info)) :
    startCall prm sp src fn rd fuel t nm r' s' = some (acts, { info with result := r', site := s' }) := by
  unfold startCall at h ⊢
  obtain ⟨⟨g, args⟩, spawn, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨decl, declared, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨acts', info'⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u, guarded, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  exact Option.bind_eq_some_iff.2 ⟨(g, args), spawn, Option.bind_eq_some_iff.2 ⟨decl, declared,
    Option.bind_eq_some_iff.2 ⟨_, info_same made, Option.bind_eq_some_iff.2 ⟨u, guarded, rfl⟩⟩⟩⟩

/-- A start at phase 0 names its values as the join reads them. -/
theorem first_names (pos : SPos) :
    (fun tag : String => s!"{pos}.{0} {tag}") = fun tag : String => s!"{pos}.0 {tag}" := by
  funext tag
  have zero : (toString (0 : Nat)).toList = ['0'] := by
    show (Nat.repr 0).toList = _
    rw [Nat.toList_repr]
    rfl
  apply String.toList_injective
  show (toString pos ++ "." ++ toString (0 : Nat) ++ " " ++ tag).toList = (toString pos ++ ".0 " ++ tag).toList
  simp only [String.toList_append, zero, show ".".toList = ['.'] by decide, show " ".toList = [' '] by decide,
    show ".0 ".toList = ['.', '0', ' '] by decide, List.append_assoc, List.cons_append, List.nil_append]

/-- An edge with no call `mkEdge` makes to a place. -/
theorem mk_one {pt : SourcePt} {established : List String} {k : Nat} (a : Arrival) {owns : List (String × String)} :
    ∃ e, mkEdge f pt established k (some a) acts none owns = [e] ∧ e.exit = none ∧ e.call = none := by
  unfold mkEdge
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, eq⟩ : ∃ z, throughCompletion f.body pt.pos pt.phase a = z := ⟨_, rfl⟩
  simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil, eq]
  exact ⟨_, rfl, rfl, rfl⟩

variable {name x : String} {pos : SPos} {caller : Option SiteCaller} {a y b c : Tok} {ck : List Tree}

theorem early5 : (leavePhase 0 ≤ 5) = False := eq_false (by decide)

/-- At one join site, control passes to the next start due there or
to phase six of the last one. -/
def chainAfter (pos : SPos) (chain : List Nat) : Arrival :=
  match chain with
  | _ :: j :: _ => ((pos.dropLast ++ [j], 5), [])
  | _ => ((pos, 6), [])

def dueFrom (f : SourceFn) (pos : SPos) (ss : List Tree) (x : String) : List Nat :=
  let i := pos.getLast?.getD 0
  let key := siteKey ss (joinSiteOf f.body pos.dropLast ss i x)
  (joinsAt f.body pos.dropLast ss key).dropWhile (· != i)

/-- The join takes the result by one declaration before any scope ends. -/
theorem join_step (form : formOf (letCall a y b ck c) = none) (marked : hasLeaf ck "spawn" = true) {e : SymEdge σ}
    (he : e ∈ stmtEdges prm sp src f ⟨name, pos, 5, caller⟩ (letCall a y b ck c) rd fuel) :
    ∃ ss acts info r s ver, blockAt f.body pos.dropLast = some ss ∧
      startCall prm sp src f.name rd fuel (.node "expr" [.node "call" ck]) (fun tag : String => s!"{pos}.0 {tag}") r s =
        some (acts, info) ∧
      e ∈ mkEdge f ⟨name, pos, 5, caller⟩ [] 0 (some (chainAfter pos (dueFrom f pos ss y.text))) []
        (some { info, after := [.declare y.text (binderName y.text pos) info.result ver] })
        [(info.result, binderName y.text pos)] := by
  have own := letCall_binding form marked
  have kind : (letCall a y b ck c).prod = "let_stmt" := rfl
  have test : testKind? (letCall a y b ck c) = none := by
    simp [testKind?, valueForm?, letCall, Tree.prod, Tree.kids]
  cases block : blockAt f.body pos.dropLast with
  | none =>
    simp only [stmtEdges, early5, test, kind, own, block, Option.getD_none, ↓reduceIte] at he
    cases he
  | some ss =>
    simp only [stmtEdges, early5, test, kind, own, block, Option.getD_none, ↓reduceIte] at he
    split at he
    · rename_i started
      exact ⟨ss, _, _, _, _, s!"{pos}.{5} {"version"}", rfl, started, he⟩
    · cases he

/-- The edge of a join makes the call the binding statement started. -/
theorem joined_edge (form : formOf (letCall a y b ck c) = none) (marked : hasLeaf ck "spawn" = true) {e : SymEdge σ}
    (he : e ∈ stmtEdges prm sp src f ⟨name, pos, 5, caller⟩ (letCall a y b ck c) rd fuel) :
    e.exit = none ∧ ∃ call acts r s, e.call = some call ∧
      startCall prm sp src f.name rd fuel (.node "expr" [.node "call" ck]) (fun tag : String => s!"{pos}.0 {tag}") r s =
        some (acts, call.info) := by
  obtain ⟨ss, acts, info, r, s, ver, _, started, mem⟩ := join_step form marked he
  unfold mkEdge at mem
  obtain ⟨⟨⟨to, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 mem
  exact ⟨rfl, _, acts, r, s, rfl, started⟩

/-- The row that starts the call has an edge with its start. -/
theorem started_edge (form : formOf (letCall a y b ck c) = none) (marked : hasLeaf ck "spawn" = true)
    (next : (followingWith f.body pos).isSome = true)
    (given : startCall prm sp src f.name rd fuel (.node "expr" [.node "call" ck]) (fun tag : String => s!"{pos}.0 {tag}") r s =
      some (acts, info)) :
    ∃ e ∈ stmtEdges prm sp src f ⟨name, pos, 0, caller⟩ (letCall a y b ck c) rd fuel, e.exit = none ∧ e.call = none ∧
      ∃ info0, e.start = some (acts, info0) ∧ info0.callee = info.callee ∧ info0.values = info.values ∧
        info0.refs = info.refs := by
  obtain ⟨target, next⟩ := Option.isSome_iff_exists.1 next
  have kind : (letCall a y b ck c).prod = "let_stmt" := rfl
  have test : testKind? (letCall a y b ck c) = none := by
    simp [testKind?, valueForm?, letCall, Tree.prod, Tree.kids]
  have noOutcome : propagated? (letCall a y b ck c) = none := by
    simp [propagated?, letCall, Tree.prod, Tree.kids]
  have kids : (letCall a y b ck c).kids = .leaf a :: .leaf y :: [.leaf b,
      .node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf c]] := rfl
  have right : (Tree.leaf a :: .leaf y :: [.leaf b,
      .node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf c]]).find? (·.prod == "ordinary_let_rhs") =
        some (.node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf c]) := by
    simp [Tree.prod]
  have expr : (Tree.node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf c]).kids.find? (·.prod == "expr") =
      some (.node "expr" [.node "call" ck]) := by
    simp [Tree.prod, Tree.kids]
  have call : spawnCall? (.node "expr" [.node "call" ck]) = some ck := spawnCall_of rfl marked
  have declared : declaredCall? prm sp src f.name (.node "expr" [.node "call" ck]) = none := by
    simp [declaredCall?, instanceOf?, callOf_none (prm := prm) (src := src) call, marked, Tree.kids]
  have object : objectOf prm src (.node "expr" [.node "call" ck]) = none := objectOf_none call
  obtain ⟨g, spawn⟩ : ∃ g, startedCall? prm src f.name (.node "expr" [.node "call" ck]) = some g := by
    unfold startCall at given
    obtain ⟨g, spawn, _⟩ := Option.bind_eq_some_iff.1 given
    exact ⟨g, spawn⟩
  have made := start_same (r' := s!"{pos}.{0} {"result"}") (s' := s!"{pos}.{0} {"call"}")
    ((congrArg (fun n => startCall prm sp src f.name rd fuel (.node "expr" [.node "call" ck]) n r s) (first_names pos)).trans
      given)
  obtain ⟨info0, eq⟩ : ∃ info0, info0 = { info with
    result := s!"{pos}.{0} {"result"}", site := s!"{pos}.{0} {"call"}" } := ⟨_, rfl⟩
  rw [← eq] at made
  have edges : stmtEdges prm sp src f ⟨name, pos, 0, caller⟩ (letCall a y b ck c) rd fuel =
      (mkEdge f ⟨name, pos, 0, caller⟩ [] 0 (followingWith f.body pos) acts none []).map
        ({ · with start := some (acts, info0) }) := by
    simp only [stmtEdges, early0, test, kind, form, noOutcome, kids, right, expr, declared, spawn, object, made,
      Option.getD_none, Option.any_none, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨e, one, exit, call⟩ := mk_one (f := f) (pt := ⟨name, pos, 0, caller⟩) (established := []) (k := 0)
    (acts := acts) (owns := []) target
  rw [edges, next, one]
  refine ⟨_, List.mem_map.2 ⟨e, List.mem_singleton.2 rfl, rfl⟩, exit, call, info0, rfl, ?_⟩
  rw [eq]
  exact ⟨rfl, rfl, rfl⟩

/-- Where the code goes to the second row of a statement, the statement moves
a part. -/
theorem second_moves {p : SourcePt} (second : p.phase = afterPartMove) (at_ : stmtAt f.body p.pos = some t)
    (kind : t.stmt.prod = "let_stmt")
    (reached : p = entryOf f ∨ ∃ e ∈ liveEdges prm sp src f, e.dst = p) :
    (partMove? (scopeAt f p.pos) t.stmt).isSome = true := by
  rcases reached with rfl | ⟨e, he, rfl⟩
  · rw [Formed.entry_phase] at second
    exact absurd second (by decide)
  · obtain ⟨mem, exit⟩ := live_edge he
    have here := (edge_at prm sp src f mem).1
    have leaves : RootTypes.leavingSlots prm src f e.dst.pos e.dst.phase = true := by
      unfold RootTypes.leavingSlots
      exact Bool.or_eq_true_iff.2 (.inl (beq_iff_eq.2 second))
    have pos := ((RootTypes.symEdges_land prm sp src e here exit).second leaves).1
    rw [pos] at at_ ⊢
    cases moves : partMove? (scopeAt f e.src.pos) t.stmt with
    | some _ => rfl
    | none =>
      have list : listStage? prm src f.name t.stmt e.src.phase = none := by simp [listStage_eq, kind]
      unfold symEdgesOf at here
      simp only [at_, list, statementMove_none moves] at here
      have prod : prodAt f.body e.src.pos = some t.stmt.prod := by simp [prodAt, at_]
      exact absurd second (RootTypes.stmtEdges_land prm sp src t.stmt _ _ prod e here exit).2.2.1

/-- The statement at a binding statement's position starts the call that its
join's edge makes. -/
theorem start_of_join {q p : SourcePt} (at_ : stmtAt f.body q.pos = some t) (binds : spawnBinding? t = some (x, ck))
    (samePos : p.pos = q.pos) (five : q.phase = 5) (begins : p.phase = 0 ∨ p.phase = afterPartMove)
    (next : (followingWith f.body q.pos).isSome = true)
    (unmoved : p.phase = 0 → partMove? (scopeAt f q.pos) t.stmt = none)
    (moved : p.phase = afterPartMove → (partMove? (scopeAt f q.pos) t.stmt).isSome = true) {e : SymEdge σ}
    (he : e ∈ symEdgesOf prm sp src f q) :
    e.exit = none ∧ ∃ call, e.call = some call ∧ ∃ e0 ∈ symEdgesOf prm sp src f p, e0.exit = none ∧
      ∃ acts info0, e0.start = some (acts, info0) ∧ info0.callee = call.info.callee ∧
        info0.values = call.info.values ∧ info0.refs = call.info.refs := by
  obtain ⟨name, pos, phase, caller⟩ := q
  obtain ⟨name', pos', phase', caller'⟩ := p
  dsimp only at at_ samePos five begins next unmoved moved
  subst samePos five
  have kind : t.stmt.prod = "let_stmt" := spawnBinding_prod binds
  have list : ∀ ph, listStage? prm src f.name t.stmt ph = none := fun ph => by simp [listStage_eq, kind]
  have ordinary : statementMove? prm src f.name (scopeAt f pos') t.stmt = partMove? (scopeAt f pos') t.stmt := by
    simp [statementMove?, stagedList?, kind]
  cases moves : partMove? (scopeAt f pos') t.stmt with
  | none =>
    obtain rfl : phase' = 0 := by
      rcases begins with h | h
      · exact h
      · have := moved h
        rw [moves] at this
        cases this
    obtain ⟨a, y, b, c, shape, _, form, marked⟩ := binding_shape binds
    rw [shape] at form
    unfold symEdgesOf at he
    simp only [at_, list, ordinary, moves] at he
    rw [shape] at he
    obtain ⟨exit, call, acts, r, s, called, given⟩ := joined_edge form marked he
    obtain ⟨e0, mem, exit0, _, info0, start, same⟩ := started_edge (name := name') (caller := caller') form marked next
      given
    refine ⟨exit, call, called, e0, ?_, exit0, acts, info0, start, same⟩
    unfold symEdgesOf
    simp only [at_, list, ordinary, moves]
    rw [shape]
    exact mem
  | some m =>
    obtain rfl : phase' = afterPartMove := by
      rcases begins with h | h
      · have := unmoved h
        rw [moves] at this
        cases this
      · exact h
    obtain ⟨a, y, b, c, ck', shape, _, form, _, marked⟩ := moved_binding binds moves
    rw [shape] at form
    have no0 : ((5 : Nat) == 0) = false := rfl
    have no11 : ((5 : Nat) == afterPartMove) = false := rfl
    have second0 : (afterPartMove == 0) = false := rfl
    have second : (afterPartMove == afterPartMove) = true := rfl
    unfold symEdgesOf at he
    simp only [at_, list, ordinary, moves, no0, no11, Bool.false_eq_true, ↓reduceIte] at he
    rw [shape] at he
    obtain ⟨exit, call, acts, r, s, called, given⟩ := joined_edge form marked he
    obtain ⟨e0, mem, exit0, call0, info0, start, same⟩ := started_edge (name := name') (caller := caller') form marked
      next given
    refine ⟨exit, call, called, ?_⟩
    unfold symEdgesOf
    simp only [at_, list, ordinary, moves, second0, second, Bool.false_eq_true, ↓reduceIte]
    rw [shape]
    refine ⟨_, List.mem_map.2 ⟨e0, mem, rfl⟩, ?_⟩
    simp only [call0]
    exact ⟨exit0, acts, info0, start, same⟩

end Function

/-! ## The program's code -/

section Program

variable {R : Reader} {src : SourceProgram}

/-- An edge of a reached point that starts a call is in the code's starts. -/
theorem listed_start (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) {e : SymEdge (R.setting src)}
    (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f) {acts : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (start : e.start = some (acts, info)) :
    (SPt.of e.src, acts, info) ∈ (R.symbolic src).starts := by
  have starts : (R.symbolic src).starts = (R.source src).fns.flatMap fun f => (partOf R src f).starts := by
    change ((R.source src).fns.map (partOf R src)).flatMap (·.starts) = _
    rw [List.flatMap_map]
  obtain ⟨settled, sig, entry, _, _, _, _, part⟩ := RootTypes.part_placed R src accepts reads laws hf
  have built : (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).starts =
      (liveEdges (R.params src) (R.stateParams src) (R.source src) f).filterMap
        fun e => e.start.map (SPt.of e.src, ·) := by
    unfold buildFn
    rw [entry]
    rfl
  rw [starts]
  refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
  rw [part, built]
  exact List.mem_filterMap.2 ⟨e, he, by
    show Option.map _ e.start = _
    rw [start]
    rfl⟩

/-- An edge of a point the function reaches is one of its live edges, where the
point's phase is one of every statement's. -/
theorem reached_edge {f : SourceFn} {p : SourcePt} (plain : p.caller = none) (named : p.fn = f.name)
    (placed : p.pos ∈ fnPositions f) (low : p.phase < 18)
    (reached : p = entryOf f ∨
      ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f, e.dst = p) {e : SymEdge (R.setting src)}
    (he : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f p) (exit : e.exit = none) :
    e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∧ e.src = p := by
  have from_ : e.src = p := ((symEdges_fine _ _ _).2.1 e he).1
  refine ⟨List.mem_filter.2 ⟨?_, ?_⟩, from_⟩
  · rw [fnEdges_eq]
    refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨p, ?_, he⟩, by simp [exit]⟩
    refine List.mem_flatMap.2 ⟨p.pos, placed, List.mem_map.2 ⟨p.phase, ?_, ?_⟩⟩
    · unfold stmtPhases
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_range.2 low))
    · obtain ⟨_, _, _, _⟩ := p
      dsimp only at plain named
      rw [plain, named]
  · have there := SiteResume.reached_point _ _ _ f reached
    rw [← from_] at there
    exact there

/-- The code has the start of a call at the point where the row of its binding
statement starts it, with the callee and the arguments its join names. -/
theorem join_start (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {f : SourceFn}
    {q p : SourcePt} {t : Tree} {x : String} {ck : List Tree} (fn : (R.source src).fn? q.fn = some f)
    (plain : q.caller = none) (five : q.phase = 5) (at_ : stmtAt f.body q.pos = some t)
    (binds : spawnBinding? t = some (x, ck)) (plain0 : p.caller = none) (sameFn : p.fn = q.fn) (samePos : p.pos = q.pos)
    (begins : p.phase = 0 ∨ p.phase = afterPartMove) (next : (followingWith f.body q.pos).isSome = true)
    (unmoved : p.phase = 0 → partMove? (scopeAt f q.pos) t.stmt = none) {st : State (R.setting src)}
    (state : R.stateAt src (SPt.of p) = some st) {start : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) start = .continuation (SPt.of q) before info after) :
    ∃ acts info0, (SPt.of p, acts, info0) ∈ (R.symbolic src).starts ∧ info0.callee = info.callee ∧
      info0.values = info.values ∧ info0.refs = info.refs := by
  have hf : f ∈ (R.source src).fns := List.mem_of_find?_eq_some fn
  have name : f.name = q.fn := RootTypes.named_fn fn
  -- The join's edge.
  obtain ⟨g, hg, _, mem⟩ := RootsLive.in_function reads into fun same => by cases same
  obtain ⟨settled, table, _, _⟩ := part_nexts R src g
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  rw [table] at mem
  obtain ⟨e, he, from_, which⟩ := continuation_edge entry mem
  obtain ⟨here, named, caller, _⟩ := edge_at _ _ _ g he
  have same : e.src = q := of_inj caller plain (congrArg SPt.fn from_).symm from_.symm
  obtain rfl : g = f := function_same reads hg hf (named.symm.trans ((congrArg SourcePt.fn same).trans name.symm))
  have placed := RootTypes.at_position he
  rw [same] at here placed
  -- The start's edge.
  obtain ⟨f', hf', named', reached⟩ := point_reached reads plain0 state
  obtain rfl : g = f' := function_same reads hg hf' (name.trans (sameFn.symm.trans named'))
  obtain ⟨exit, call, called, e0, mem0, exit0, acts, info0, started, equal⟩ := start_of_join at_ binds samePos five
    begins next unmoved (fun second => by
      rw [← samePos] at at_ ⊢
      exact second_moves second at_ (spawnBinding_prod binds) reached) here
  have low : p.phase < 18 := by
    rcases begins with h | h <;> rw [h] <;> decide
  obtain ⟨live, from0⟩ := reached_edge plain0 named' (samePos ▸ placed) low reached mem0 exit0
  have listed := listed_start accepts reads laws hg live started
  rw [from0] at listed
  refine ⟨acts, info0, listed, ?_⟩
  rcases which with ⟨c, called', eq⟩ | ends
  · rw [called] at called'
    cases called'
    rw [← eq]
    exact equal
  · rw [exit] at ends
    cases ends

end Program

end DescribeProof.JoinEdges

end Kernel
