module

public import Whitefoot.DescribeProof.Expressions.Operations
public import Whitefoot.DescribeProof.Expressions.StageRows
public import Whitefoot.DescribeProof.RootTypes.Rowed

/-!
# Where the operations of an edge stand [STATE-3, OP-17]

The acts of an edge of a point's row are blocks: the acts of an expression the
statement evaluates, the step of a counted loop's binder, and acts among which
no operation stands (`symEdges_blocks`). `PointReads` names the expressions and
what each is read by. What takes a call's result has no operation. So a fact of
each expression's operations, and of the binder's step, is one of every
operation of the edge.
-/

@[expose] public section


namespace Kernel.DescribeProof.RowBlocks

open _root_.Kernel.DescribeProof.Formed
open RootTypes (scopeReads heldReads kind_plain mem_index)
open CallPoints (StageReads)

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}
  {f : SourceFn} {pt : SourcePt}

/-! ## The blocks -/

/-- Lists `E` holds of and lists without an operation, one after the other. -/
inductive Laid (E : List (Act σ) → Prop) : List (Act σ) → Prop
  | free {xs : List (Act σ)} (h : RowFree xs) : Laid E xs
  | row {xs : List (Act σ)} (h : E xs) : Laid E xs
  | append {xs ys : List (Act σ)} (h : Laid E xs) (h' : Laid E ys) : Laid E (xs ++ ys)

/-- The step of a counted loop's binder: the binder's value, one, and their sum. -/
def Counted (sp : SourceStateParams σ) (xs : List (Act σ)) : Prop :=
  ∃ root a one next ty, sp.litTy (.int 64 false 1) = some ty ∧
    xs = [.read a root [], .lit one (.int 64 false 1) ty, .row next (rowKeyOf "+" []) [a, one] ty]

/-- The acts of one of the expressions `R` gives, or of a binder's step. -/
def Evaluates (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (R : ActReads σ → Tree → Prop)
    (xs : List (Act σ)) : Prop :=
  (∃ rd e fuel name x, R rd e ∧ exprActs prm sp src rd σ.truth fuel name e = some (xs, x)) ∨ Counted sp xs

/-- The expressions a statement's row evaluates, each with what it is read by. -/
inductive StmtReads (sp : SourceStateParams σ) (f : SourceFn) (pos : SPos) (s : Tree) (rd : ActReads σ) :
    ActReads σ → Tree → Prop
  | right {rhs e : Tree} (is : s.prod = "let_stmt") (right : s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
      (expr : rhs.kids.find? (·.prod == "expr") = some e) : StmtReads sp f pos s rd rd e
  | outcome {e : Tree} (is : s.prod = "let_stmt") (h : propagated? s = some e) : StmtReads sp f pos s rd rd e
  | own {e : Tree} (is : s.prod = "give_stmt" ∨ s.prod = "set_stmt")
      (expr : s.kids.find? (·.prod == "expr") = some e) : StmtReads sp f pos s rd rd e
  | result {e : Tree} (is : s.prod = "return_stmt") (mem : e ∈ s.kids.filter (·.prod == "expr")) :
      StmtReads sp f pos s rd rd e
  | discarded {c : Tree} {rest : List Tree} (is : s.prod = "expr_stmt") (kids : s.kids = c :: rest) :
      StmtReads sp f pos s rd rd (.node "expr" [c])
  | condition {c : Tree} (is : (testKind? s).getD s.prod = "if_stmt")
      (expr : ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some c) : StmtReads sp f pos s rd rd c
  | scrutinee {c : Tree} (is : (testKind? s).getD s.prod = "match_stmt")
      (expr : ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some c) :
      StmtReads sp f pos s rd rd (dispatchedExpr c)
  | guard {g : Tree} (is : s.prod = "atomic_stmt") (h : atomicGuard? s = some g) :
      StmtReads sp f pos s rd (guardReadsAt sp f pos s rd) g

/-- The expressions the row of a point evaluates: an element of a result list,
or those of the statement, over the values its first row held where it moves a
part. -/
def PointReads (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt)
    (rd' : ActReads σ) (e : Tree) : Prop :=
  ∃ s0, stmtAt f.body pt.pos = some s0 ∧
    ((∃ es i second e0, listStage? prm src f.name s0.stmt pt.phase = some (es, i, second) ∧ es[i]? = some e0 ∧
        StageReads pt (scopeReads prm sp src f pt.pos) e0 second rd' e) ∨
      listStage? prm src f.name s0.stmt pt.phase = none ∧
        (partMove? (scopeAt f pt.pos) s0.stmt = none ∧ pt.phase = 0 ∧
            StmtReads sp f pt.pos s0.stmt (scopeReads prm sp src f pt.pos) rd' e ∨
          ∃ m, partMove? (scopeAt f pt.pos) s0.stmt = some m ∧ pt.phase = afterPartMove ∧
            StmtReads sp f pt.pos m.stmt (heldReads m pt.pos (scopeReads prm sp src f pt.pos)) rd' e))

theorem Laid.mono {E E' : List (Act σ) → Prop} (sub : ∀ xs, E xs → E' xs) {xs : List (Act σ)} (h : Laid E xs) :
    Laid E' xs := by
  induction h with
  | free h => exact .free h
  | row h => exact .row (sub _ h)
  | append _ _ ih ih' => exact .append ih ih'

theorem laid_flat {E : List (Act σ) → Prop} {α : Type _} {g : α → List (Act σ)} :
    ∀ {l : List α}, (∀ x ∈ l, Laid E (g x)) → Laid E (l.flatMap g)
  | [], _ => .free fun _ h => by cases h
  | x :: l, h => by
    rw [List.flatMap_cons]
    exact .append (h x List.mem_cons_self) (laid_flat fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem Evaluates.mono {R R' : ActReads σ → Tree → Prop} (sub : ∀ rd e, R rd e → R' rd e) {xs : List (Act σ)}
    (h : Evaluates prm sp src R xs) : Evaluates prm sp src R' xs :=
  h.imp_left fun ⟨rd, e, fuel, name, x, r, made⟩ => ⟨rd, e, fuel, name, x, sub rd e r, made⟩

/-! ## Acts without an operation -/

theorem free_nil : RowFree ([] : List (Act σ)) := fun _ h => by cases h

theorem free_cons {a : Act σ} {acts : List (Act σ)} (h : plainAct a = true) (rest : RowFree acts) :
    RowFree (a :: acts) := fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (rest b)

theorem free_map {α : Type _} {l : List α} {g : α → Act σ} (h : ∀ x ∈ l, plainAct (g x) = true) :
    RowFree (l.map g) := by
  intro a mem
  obtain ⟨x, there, rfl⟩ := List.mem_map.1 mem
  exact h x there

theorem free_flat {α : Type _} {l : List α} {g : α → List (Act σ)} (h : ∀ x ∈ l, RowFree (g x)) :
    RowFree (l.flatMap g) := by
  intro a mem
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.1 mem
  exact h x there a mem

theorem free_flatten {l : List (List (Act σ))} (h : ∀ x ∈ l, RowFree x) : RowFree l.flatten := by
  intro a mem
  obtain ⟨x, there, mem⟩ := List.mem_flatten.1 mem
  exact h x there a mem

theorem gives_use {α : Type _} {o : Option α} {x : α} {Q : α → Prop} (h : o = some x) (all : Gives o Q) : Q x :=
  all x h

theorem reading_free {q : PlaceAt} {name : String} {act : Act σ} (h : q.reading name = some act) :
    plainAct act = true := by
  unfold PlaceAt.reading at h
  split at h
  · cases h
    rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl

theorem writing_free {q : PlaceAt} {v ver : String} {act : Act σ} (h : q.writing v ver = some act) :
    plainAct act = true := by
  unfold PlaceAt.writing at h
  split at h
  · cases h
    rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl

theorem target_free {fuel : Nat} {name v : String} {p : Tree} {acts : List (Act σ)}
    (h : targetActs rd fuel name v p = some acts) : RowFree acts := by
  suffices Gives (targetActs rd fuel name v p) RowFree from this _ h
  unfold targetActs
  refine gives_bind (Q := fun x => RowFree x.1) (fun ⟨_, _⟩ made => place_rowFree made) fun ⟨_, _⟩ h => ?_
  exact gives_bind (Q := fun a => plainAct a = true) (fun _ made => writing_free made) fun _ h' =>
    gives_some (rowFree_append h (rowFree_one h'))

theorem call_free {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String} {result site : String}
    {acts : List (Act σ)} {info : CallInfo σ} (h : callInfoOf rd fuel dc nm result site = some (acts, info)) :
    RowFree acts := by
  unfold callInfoOf at h
  exact rowFree_argument (call_evaluates (atoms_evaluate rd fuel) h).1

theorem start_free {caller : String} {fuel : Nat} {e : Tree} {nm : String → String} {result site : String}
    {acts : List (Act σ)} {info : CallInfo σ}
    (h : startCall prm sp src caller rd fuel e nm result site = some (acts, info)) : RowFree acts := by
  unfold startCall at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, made, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact call_free made

theorem put_free {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree} {nm : String → String}
    {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) : plainAct put = true := by
  unfold updateActs at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨⟨_, _⟩, take, h⟩ := Option.bind_eq_some_iff.mp h
    cases take
  all_goals
    obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rfl

theorem update_free {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree} {nm : String → String}
    {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) : RowFree acts :=
  rowFree_argument (RootTypes.update_arguments h).1

theorem moved_free {fuel : Nat} {pos : SPos} {m : PartMove} {nm : String → String} {acts : List (Act σ)}
    (h : partMoveActs rd fuel pos m nm = some acts) : RowFree acts := by
  suffices Gives (partMoveActs rd fuel pos m nm) RowFree from this _ h
  unfold partMoveActs
  refine gives_bind (Q := fun holds => ∀ x ∈ holds, RowFree x) (gives_mapM _ fun ⟨x, a⟩ _ => ?_) fun holds each =>
    gives_some (rowFree_append (free_flatten each) (free_map fun _ _ => rfl))
  dsimp only
  refine gives_bind (gives_any _) fun _ _ => ?_
  exact gives_bind (Q := fun x => RowFree x.1) (fun ⟨_, _⟩ made => atom_rowFree made) fun ⟨_, _⟩ ha =>
    gives_some (rowFree_append ha (rowFree_one rfl))

theorem handles_free {inner : List (String × String)} {fuel : Nat} {nm : Nat → String → String} :
    ∀ {l : List (Tree × Nat)} {acts : List (Act σ)}, handleReads inner rd fuel nm l = some acts → RowFree acts
  | [], _, h => by rw [handleReads] at h; cases h; exact free_nil
  | (_, _) :: rest, _, h => by
    rw [handleReads] at h
    obtain ⟨⟨_, _⟩, p, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · obtain ⟨_, hr, restRead⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, tail, eq⟩ := Option.bind_eq_some_iff.mp restRead
      cases eq
      exact rowFree_append (place_rowFree p) (free_cons (reading_free hr) (handles_free tail))
    · cases h

theorem binds_free {tag : Nat → String → String} :
    ∀ {l : List ((Tree × String × String) × Nat)} {acts : List (Act σ)}, stateBinds sp rd tag l = some acts → RowFree acts
  | [], _, h => by rw [stateBinds] at h; cases h; exact free_nil
  | ((_, _, _), _) :: rest, _, h => by
    rw [stateBinds] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨_, r, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact free_cons rfl (free_cons rfl (free_cons rfl (binds_free r)))

def HoldsFree (m : Option (Matched σ)) : Prop := Gives m fun m => RowFree m.hold ∧ RowFree m.drop

theorem value_holds (x : String) (pos : SPos) (v : String) :
    HoldsFree (σ := σ) (some (.value (binderName x pos) v)) :=
  gives_some ⟨free_cons rfl free_nil, free_cons rfl free_nil⟩

theorem matched_holds (rd : ActReads σ) (refOf : σ.Ty → Option σ.Ty) (fuel : Nat) (x : String) (pos : SPos)
    (v : String) (e : Tree) : HoldsFree (matchedOf rd refOf fuel (binderName x pos) v e) := by
  have plain : ∀ m : Matched σ, m.hold = [] → m.drop = [] → HoldsFree (some m) := fun m hh hd =>
    gives_some ⟨hh ▸ free_nil, hd ▸ free_nil⟩
  have place : ∀ p : Tree, HoldsFree ((placeActs rd v fuel p).bind fun (_, q) =>
      match q.root, q.through.or (if (scrutineeThrough? e).isSome then some v else none) with
      | some root, none => some { root := some root, path := q.path }
      | root, some ref => some
        { root, path := q.path, through := some ref, values := !(scrutineeThrough? e).isSome,
          refTy := fun variant field =>
            ((rd.exprTy (dispatchedExpr e)).bind (σ.payloadField · variant field)).bind fun (_, ty) => refOf ty }
      | none, none => none) := by
    intro p
    refine gives_bind (gives_any _) fun ⟨_, q⟩ _ => ?_
    dsimp only
    split
    · exact plain _ rfl rfl
    · exact plain _ rfl rfl
    · exact gives_none
  unfold matchedOf
  dsimp only
  split
  · exact place _
  · split
    · exact place _
    · exact value_holds _ _ _
  · exact value_holds _ _ _

theorem bind_free {m : Matched σ} {nm : String → String} {blk : SPos} {arm : Tree} {after : List (Act σ)}
    (held : RowFree m.hold ∧ RowFree m.drop) (h : RowFree after) : Gives (bindPayloads m nm blk arm after) RowFree := by
  have payload : ∀ name variant field, Gives (m.payload name variant field) fun a => plainAct a = true := by
    intro name variant field
    unfold Matched.payload
    split
    · exact gives_map (gives_any _) fun _ _ => rfl
    · exact gives_map (gives_any _) fun _ _ => rfl
    · split
      · exact gives_some rfl
      · exact gives_map (gives_any _) fun _ _ => rfl
  unfold bindPayloads
  split
  · refine gives_bind (Q := fun ys => ∀ y ∈ ys, plainAct y.1 = true ∧ plainAct y.2 = true)
      (gives_mapM _ fun ⟨_, _⟩ _ => ?one) fun takes each => ?all
    case one => exact gives_bind (payload _ _ _) fun _ ha => gives_some ⟨ha, rfl⟩
    case all => exact gives_some (rowFree_append (rowFree_append (rowFree_append (rowFree_append held.1
        (free_map fun y hy => (each y hy).1)) h) (free_map fun y hy => (each y hy).2)) held.2)
  · exact gives_some h

/-! ## An expression's acts -/

/-- An expression that applies no row makes no operation. -/
theorem expr_rowFree {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)} {truth : σ.Ty}
    (none_ : rowApplied prm src e = none) (made : exprActs prm sp src rd truth fuel name e = some (acts, x)) :
    RowFree acts := by
  have whole := made
  unfold rowApplied at none_
  unfold exprActs at made
  dsimp only at none_ made
  split at made
  · next hk =>
    rw [hk] at none_
    cases none_
  · exact atom_rowFree made
  · next hk =>
    rw [hk] at none_
    cases none_
  · next ck hk =>
    split at made
    · next row target =>
      rw [hk] at none_
      have none_ : (match resolveCall prm src (.node "call" ck) with
          | .operation row => some (rowKeyOf row (callTargs ck), (callArgs ck).map Prod.snd)
          | _ => none) = none := none_
      rw [target] at none_
      cases none_
    · next target => exact exchange_rowFree hk target whole
    · obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
      cases made
      exact rowFree_one rfl
    · obtain ⟨parts, each, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
      cases made
      exact rowFree_append (parts_of _ 0 _ each).rowFree (rowFree_one rfl)
    · cases made
  · cases made

/-- The one operation of an expression ends its acts. -/
theorem operation_last {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)} {truth : σ.Ty}
    (made : exprActs prm sp src rd truth fuel name e = some (acts, x)) :
    RowFree acts ∨ ∃ xs n r args ty, RowFree xs ∧ acts = xs ++ [.row n r args ty] := by
  cases applied : rowApplied prm src e with
  | none => exact .inl (expr_rowFree applied made)
  | some found =>
    obtain ⟨r, args⟩ := found
    obtain ⟨_, _, ps, ty, _, _, parts, shape, _⟩ := operation_shape applied made Unit default [] 0
    exact .inr ⟨_, _, _, _, _, parts.rowFree, shape⟩

section Blocks

variable {R : ActReads σ → Tree → Prop} {fuel : Nat}

theorem expr_laid {rd' : ActReads σ} {name x : String} {e : Tree} {acts : List (Act σ)}
    (made : exprActs prm sp src rd' σ.truth fuel name e = some (acts, x)) (h : R rd' e) :
    Laid (Evaluates prm sp src R) acts := .row (.inl ⟨rd', e, fuel, name, x, h, made⟩)

/-- So they do where acts after the operation are kept for later. -/
theorem taken_laid {name x : String} {e : Tree} {acts : List (Act σ)}
    (made : exprActs prm sp src rd σ.truth fuel name e = some (acts, x)) (h : R rd e) (late : Act σ → Bool)
    (now : ∀ n r args ty, late (.row n r args ty) = false) :
    Laid (Evaluates prm sp src R) (acts.take (acts.length - ((acts.drop (acts.length - 1)).filter late).length)) := by
  rcases operation_last made with free | ⟨xs, n, r, args, ty, _, shape⟩
  · exact .free fun a mem => free a (List.mem_of_mem_take mem)
  · have none_ : (acts.drop (acts.length - 1)).filter late = [] := by
      have len : acts.length - 1 = xs.length := by rw [shape]; simp
      rw [len, shape, List.drop_left]
      simp [now]
    rw [none_, List.length_nil, Nat.sub_zero, List.take_length]
    exact expr_laid made h

theorem parts_laid {N : Nat → String} {es : List Tree} {parts : List (List (Act σ) × String)}
    (made : (es.zipIdx.mapM fun (e, i) => exprActs prm sp src rd σ.truth fuel (N i) e) = some parts)
    (all : ∀ e ∈ es, R rd e) : Laid (Evaluates prm sp src R) (parts.flatMap (·.1)) :=
  laid_flat (gives_mapM (P := fun x : List (Act σ) × String => Laid (Evaluates prm sp src R) x.1) _
    (fun ⟨_, _⟩ mem ⟨_, _⟩ h => expr_laid h (all _ (mem_index mem))) parts made)

theorem counted_laid {root a one next : String} {ty : σ.Ty} {last : Act σ}
    (lit : sp.litTy (.int 64 false 1) = some ty) (plain : plainAct last = true) :
    Laid (Evaluates prm sp src R)
      [.read a root [], .lit one (.int 64 false 1) ty, .row next (rowKeyOf "+" []) [a, one] ty, last] :=
  Laid.append (xs := [.read a root [], .lit one (.int 64 false 1) ty, .row next (rowKeyOf "+" []) [a, one] ty])
    (ys := [last]) (.row (.inr ⟨root, a, one, next, ty, lit, rfl⟩)) (.free (rowFree_one plain))

end Blocks

/-! ## Edges -/

section Edges

variable {E : List (Act σ) → Prop}

def After : Option (SymCall σ) → Prop
  | none => True
  | some c => RowFree c.after

/-- The acts of each edge are blocks, and what takes its call's result has no operation. -/
def Edges (E : List (Act σ) → Prop) (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, Laid E e.acts ∧ After e.call

theorem mkEdge_blocks {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)} (h : Laid E acts) (post : After call) :
    Edges E (mkEdge f pt established k q acts call owns) := by
  intro e he
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, he⟩ := List.mem_map.1 he
  have leaves : ∀ l : List String, RowFree (l.map (Act.leave (σ := σ))) := fun l => free_map fun _ _ => rfl
  cases call with
  | none =>
    subst he
    exact ⟨.append h (.free (leaves _)), trivial⟩
  | some c =>
    subst he
    exact ⟨h, rowFree_append post (leaves _)⟩

theorem edges_nil : Edges E ([] : List (SymEdge σ)) := fun _ h => by cases h

theorem edges_append {xs ys : List (SymEdge σ)} (h : Edges E xs) (h' : Edges E ys) : Edges E (xs ++ ys) :=
  fun e mem => (List.mem_append.1 mem).elim (h e) (h' e)

theorem edges_flat {α : Type _} {l : List α} {g : α → List (SymEdge σ)} (h : ∀ x ∈ l, Edges E (g x)) :
    Edges E (l.flatMap g) := by
  intro e mem
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.1 mem
  exact h x there e mem

theorem edges_zip {α : Type} {l : List α} {g : α × Nat → List (SymEdge σ)} (h : ∀ x ∈ l, ∀ k, Edges E (g (x, k))) :
    Edges E (l.zipIdx.flatMap g) := edges_flat fun ⟨x, k⟩ mem => h x (mem_index mem) k

theorem edges_map {es : List (SymEdge σ)} {g : SymEdge σ → SymEdge σ}
    (same : ∀ e, (g e).acts = e.acts ∧ (g e).call = e.call) (h : Edges E es) : Edges E (es.map g) := by
  intro e mem
  obtain ⟨e', there, rfl⟩ := List.mem_map.1 mem
  rw [(same e').1, (same e').2]
  exact h e' there

theorem Edges.mono {E' : List (Act σ) → Prop} (sub : ∀ xs, E xs → E' xs) {es : List (SymEdge σ)} (h : Edges E es) :
    Edges E' es := fun e mem => ⟨(h e mem).1.mono sub, (h e mem).2⟩

theorem afterPut {info : CallInfo σ} {put : Act σ} (h : plainAct put = true) :
    After (some { info, after := [put] }) := rowFree_one h

end Edges

/-! ## A statement's row -/

set_option maxHeartbeats 4000000 in
theorem stmtEdges_blocks (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (s : Tree) (rd : ActReads σ)
    (fuel : Nat) :
    Edges (Evaluates prm sp src fun rd' e => pt.phase = 0 ∧ StmtReads sp f pt.pos s rd rd' e)
      (stmtEdges prm sp src f pt s rd fuel) := by
  generalize same : (fun (rd' : ActReads σ) (e : Tree) => pt.phase = 0 ∧ StmtReads sp f pt.pos s rd rd' e) = R
  have reads : ∀ {rd' e}, pt.phase = 0 → StmtReads sp f pt.pos s rd rd' e → R rd' e := fun zero h => by
    rw [← same]
    exact ⟨zero, h⟩
  clear same
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  have hEdge : ∀ (k : Nat) q acts call owns, Laid (Evaluates prm sp src R) acts → After call →
      Edges (Evaluates prm sp src R) (edge k q acts call owns) := fun _ _ _ _ _ h post => mkEdge_blocks h post
  have hWith : ∀ est (k : Nat) q dc after, RowFree after →
      Edges (Evaluates prm sp src R) (callEdgeWith est k q dc after) := by
    intro est k q dc after post
    simp only [callEdgeWith]
    split
    · exact mkEdge_blocks (.free (call_free (by assumption))) post
    · exact edges_nil
  have hCall : ∀ (k : Nat) q dc after, RowFree after → Edges (Evaluates prm sp src R) (callEdge k q dc after) :=
    fun k q dc after => hWith [] k q dc after
  have hBranches : ∀ acts c, Laid (Evaluates prm sp src R) acts → Edges (Evaluates prm sp src R) (branches acts c) :=
    fun acts c h => edges_append (hEdge _ _ _ _ _ (.append h (.free (rowFree_one rfl))) trivial)
      (hEdge _ _ _ _ _ (.append h (.free (rowFree_one rfl))) trivial)
  have hSteps : ∀ after v m, RowFree after → HoldsFree m → ∀ y ∈ armSteps after v m, RowFree y.1 := by
    intro after v m ha hm
    simp only [armSteps]
    have getD_all : ∀ {o : Option (List (List (Act σ) × List String))}, (Gives o fun ys => ∀ y ∈ ys, RowFree y.1) →
        ∀ y ∈ o.getD [], RowFree y.1 := by
      intro o h
      cases o with
      | none => exact fun _ no => absurd no List.not_mem_nil
      | some ys => exact h ys rfl
    refine getD_all (gives_bind (gives_any _) fun pats _ => gives_mapM _ fun ⟨a, k⟩ _ => ?_)
    dsimp only
    cases m with
    | none =>
      cases armBinders a with
      | nil => exact gives_some (free_cons rfl ha)
      | cons _ _ => exact gives_none
    | some m => exact gives_map (bind_free (hm m rfl) ha) fun _ h => free_cons rfl h
  have hArms : ∀ acts after v m, Laid (Evaluates prm sp src R) acts → RowFree after → HoldsFree m →
      Edges (Evaluates prm sp src R) (armEdges acts after v m) := by
    intro acts after v m h ha hm
    simp only [armEdges]
    exact edges_zip fun ⟨steps, est⟩ there k => mkEdge_blocks (.append h (.free (hSteps after v m ha hm _ there))) trivial
  have hReturned : ∀ x ∈ returned, RowFree x.2 := by
    intro x hx
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, _, rfl⟩ := hx
    dsimp only
    split
    · exact free_map fun _ _ => rfl
    · exact free_nil
  have hSucceeded : ∀ v, RowFree (succeeded v) := fun v => free_flat fun x _ =>
    free_cons rfl (free_cons rfl (free_cons rfl (free_cons rfl (free_cons rfl free_nil))))
  have hFailed : ∀ v, RowFree (failed v) := by
    intro v
    simp only [failed]
    refine free_cons rfl ?_
    cases failure with
    | none => exact free_nil
    | some p =>
      obtain ⟨ty, k⟩ := p
      exact free_cons rfl (free_cons rfl (free_cons rfl (free_cons rfl free_nil)))
  have hEnding : ∀ (k : Nat) acts call, Laid (Evaluates prm sp src R) acts → After call →
      Edges (Evaluates prm sp src R) (ending k acts call) := by
    intro k acts call h post e he
    simp only [ending] at he
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 he
    exact ⟨h, post⟩
  have hReturning : ∀ (k : Nat) acts, Laid (Evaluates prm sp src R) acts →
      Edges (Evaluates prm sp src R) (returning k acts) := by
    intro k acts h
    simp only [returning]
    split
    · exact hEnding _ _ _ h trivial
    · exact edges_flat fun x hx => hEdge _ _ _ _ _ (.append h (.free (hReturned x hx))) trivial
  have hReturningCall : ∀ (k : Nat) dc after, RowFree after →
      Edges (Evaluates prm sp src R) (returningCall k dc after) := by
    intro k dc after post
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _ (.free (call_free (by assumption))) post
      · exact edges_nil
    · exact edges_flat fun x hx => hCall _ _ _ _ (rowFree_append post (hReturned x hx))
  have hObject : ∀ q e name holder after, RowFree after →
      Edges (Evaluates prm sp src R) (objectEdge q e name holder after) := by
    intro q e name holder after h
    simp only [objectEdge]
    split
    · split
      · exact edges_map (fun _ => ⟨rfl, rfl⟩) (hEdge _ _ _ _ _ (.free (rowFree_append (rowFree_append
          (atom_rowFree (by assumption)) (rowFree_one rfl)) h)) trivial)
      · exact edges_nil
    · exact edges_nil
  have hStart : ∀ q e, Edges (Evaluates prm sp src R) (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · exact edges_map (fun _ => ⟨rfl, rfl⟩) (hEdge _ _ _ _ _ (.free (start_free (by assumption))) trivial)
    · exact edges_nil
  have hApart : ∀ es, apart = some es → Edges (Evaluates prm sp src R) es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      split
      · split
        · refine hEdge _ _ _ _ _ (.free (rowFree_append (rowFree_append (rowFree_append
            (place_rowFree (by assumption)) ?_) ?_) ?_)) trivial
          · refine free_cons (reading_free (by assumption)) (free_map
              (gives_use (Q := fun ys : List (Act σ × Act σ) => ∀ y ∈ ys, plainAct y.1 = true) (by assumption) ?_))
            refine gives_mapM (P := fun y : Act σ × Act σ => plainAct y.1 = true) _ ?_
            rintro ⟨_, _⟩ _
            try dsimp only
            split <;> first | exact gives_some rfl | exact gives_none
          · refine gives_use (Q := RowFree (σ := σ)) (by assumption) ?_
            repeat' first
              | exact gives_none
              | exact gives_some free_nil
              | exact gives_some (free_cons rfl free_nil)
              | split
          · refine free_map (gives_use (Q := fun ys : List (Act σ × Act σ) => ∀ y ∈ ys, plainAct y.2 = true)
              (by assumption) ?_)
            refine gives_mapM (P := fun y : Act σ × Act σ => plainAct y.2 = true) _ ?_
            rintro ⟨_, _⟩ _
            try dsimp only
            split <;> first | exact gives_some rfl | exact gives_none
        · exact edges_nil
      · exact edges_nil
    · cases h
  have hListed : ∀ acts, listed = some acts → RowFree acts := by
    intro acts made
    simp only [listed] at made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, made⟩ := RootTypes.guarded made
    cases made
    refine free_cons rfl (rowFree_append ?_ (free_cons rfl free_nil))
    exact free_flat fun ⟨_, _⟩ _ => free_cons rfl (free_cons rfl free_nil)
  -- The expressions, by the statement's kind.
  have hRight : pt.phase = 0 → (testKind? s).getD s.prod = "let_stmt" → ∀ e,
      (s.kids.find? (·.prod == "ordinary_let_rhs")).bind expr? = some e → R rd e := by
    intro zero d e h
    obtain ⟨rhs, right, expr⟩ := Option.bind_eq_some_iff.1 h
    exact reads zero (.right (kind_plain d (by decide) (by decide)) right expr)
  have hOutcome : pt.phase = 0 → (testKind? s).getD s.prod = "let_stmt" → ∀ e, propagated? s = some e → R rd e :=
    fun zero d e h => reads zero (.outcome (kind_plain d (by decide) (by decide)) h)
  have hGive : pt.phase = 0 → (testKind? s).getD s.prod = "give_stmt" → ∀ e, expr? s = some e → R rd e :=
    fun zero d e h => reads zero (.own (.inl (kind_plain d (by decide) (by decide))) h)
  have hSet : pt.phase = 0 → (testKind? s).getD s.prod = "set_stmt" → ∀ e, expr? s = some e → R rd e :=
    fun zero d e h => reads zero (.own (.inr (kind_plain d (by decide) (by decide))) h)
  have hResult : pt.phase = 0 → (testKind? s).getD s.prod = "return_stmt" →
      ∀ e ∈ s.kids.filter (·.prod == "expr"), R rd e :=
    fun zero d e h => reads zero (.result (kind_plain d (by decide) (by decide)) h)
  have hSingle : pt.phase = 0 → (testKind? s).getD s.prod = "return_stmt" →
      ∀ e, s.kids.filter (·.prod == "expr") = [e] → R rd e :=
    fun zero d e h => hResult zero d e (by rw [h]; exact List.mem_cons_self)
  have hDiscard : pt.phase = 0 → (testKind? s).getD s.prod = "expr_stmt" → ∀ c rest, s.kids = c :: rest →
      R rd (.node "expr" [c]) :=
    fun zero d c rest h => reads zero (.discarded (kind_plain d (by decide) (by decide)) h)
  have hCondition : pt.phase = 0 → (testKind? s).getD s.prod = "if_stmt" → ∀ c, expr? form = some c → R rd c :=
    fun zero d c h => reads zero (.condition d h)
  have hScrutinee : pt.phase = 0 → (testKind? s).getD s.prod = "match_stmt" → ∀ c, expr? form = some c →
      R rd (dispatchedExpr c) := fun zero d c h => reads zero (.scrutinee d h)
  have hGuard : pt.phase = 0 → (testKind? s).getD s.prod = "atomic_stmt" → ∀ acts, guard = some acts →
      Laid (Evaluates prm sp src R) acts := by
    intro zero d acts h
    simp only [guard] at h
    split at h
    · next g found =>
      obtain ⟨⟨_, _⟩, eval, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .append (expr_laid eval (reads zero (.guard (kind_plain d (by decide) (by decide)) found)))
        (.free (rowFree_one rfl))
    · cases h
      exact .free free_nil
  clear_value callEdgeWith callEdge onEdge branches armSteps armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone succeeded failed returned guard
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ _ (.free free_nil) trivial
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  -- Each branch is a few matches around edges of the shapes above.
  all_goals
    repeat' first
      | with_reducible exact edges_nil
      | with_reducible exact free_nil
      | exact trivial
      | with_reducible exact handles_free (by assumption)
      | with_reducible exact binds_free (by assumption)
      | with_reducible exact atom_rowFree (by assumption)
      | with_reducible exact target_free (by assumption)
      | with_reducible exact update_free (by assumption)
      | with_reducible exact afterPut (put_free (by assumption))
      | exact afterPut rfl
      | with_reducible exact hGuard at_ dispatched _ rfl
      | with_reducible exact hGuard at_ dispatched _ (by assumption)
      | with_reducible refine hWith _ _ _ _ _ ?_
      | with_reducible refine hCall _ _ _ _ ?_
      | with_reducible exact hStart _ _
      | with_reducible refine hReturningCall _ _ _ ?_
      | with_reducible exact hApart _ rfl
      | with_reducible exact hApart _ (by assumption)
      | with_reducible exact hListed _ rfl
      | with_reducible exact hListed _ (by assumption)
      | with_reducible exact hSucceeded _
      | with_reducible exact hFailed _
      | exact matched_holds _ _ _ _ _ _ _
      | exact value_holds _ _ _
      | with_reducible refine hBranches _ _ ?_
      | with_reducible refine hArms _ _ _ _ ?_ ?_ ?_
      | with_reducible refine hEnding _ _ _ ?_ ?_
      | with_reducible refine hReturning _ _ ?_
      | with_reducible refine hObject _ _ _ _ _ ?_
      | with_reducible refine hEdge _ _ _ _ _ ?_ ?_
      | with_reducible refine edges_append ?_ ?_
      | with_reducible refine rowFree_append ?_ ?_
      | with_reducible exact expr_laid (by assumption) (hRight at_ dispatched _ (by assumption))
      | with_reducible exact expr_laid (by assumption) (hOutcome at_ dispatched _ (by assumption))
      | with_reducible exact expr_laid (by assumption) (hGive at_ dispatched _ (by assumption))
      | with_reducible exact expr_laid (by assumption) (hSet at_ dispatched _ (by assumption))
      | with_reducible exact expr_laid (by assumption) (hCondition at_ dispatched _ (by assumption))
      | with_reducible exact expr_laid (by assumption) (hDiscard at_ dispatched _ _ (by assumption))
      | exact expr_laid (by assumption) (hSingle at_ dispatched _ (by assumption))
      | exact taken_laid (by assumption) (hScrutinee at_ dispatched _ (by assumption)) _ fun _ _ _ _ => rfl
      | exact parts_laid (N := fun i => nm s!"value {i}") (by assumption) (hResult at_ dispatched)
      | exact counted_laid (by assumption) rfl
      | exact edges_zip fun ⟨_, _⟩ mem _ => hWith _ _ _ _ _ (hSteps _ _ _ free_nil (value_holds _ _ _) _ mem)
      | with_reducible refine Laid.append ?_ ?_
      | with_reducible refine Laid.free ?_
      | (intro a ha
         have ok := (List.mem_filter.1 ha).2
         cases a <;> first | rfl | cases ok)
      | exact free_map fun _ _ => rfl
      | refine free_cons rfl ?_
      | split
      | (dsimp only)

/-! ## An element of a result list -/

theorem listEdges_blocks (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ)
    (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) :
    Edges (Evaluates prm sp src fun rd' e => ∃ e0, es[i]? = some e0 ∧ StageReads pt rd e0 second rd' e)
      (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd' e leaves, (∃ e0, es[i]? = some e0 ∧ StageReads pt rd e0 second rd' e) → RowFree leaves →
      Edges (Evaluates prm sp src fun rd' e => ∃ e0, es[i]? = some e0 ∧ StageReads pt rd e0 second rd' e)
        (value rd' e leaves) := by
    intro rd' e leaves r h
    simp only [value]
    split
    · split
      · exact mkEdge_blocks (.free (call_free (by assumption))) h
      · exact edges_nil
    · split
      · exact edges_map (fun _ => ⟨rfl, rfl⟩) (mkEdge_blocks (.free (rowFree_append (rowFree_append
          (atom_rowFree (by assumption)) (rowFree_one rfl)) h)) trivial)
      · exact edges_nil
    · exact edges_nil
    · split
      · next made => exact mkEdge_blocks (.append (expr_laid made r) (.free h)) trivial
      · exact edges_nil
  clear_value value
  split
  · exact edges_nil
  · next e0 there =>
    split
    · next whole => exact hValue _ _ _ ⟨e0, there, .inl ⟨whole, rfl, rfl⟩⟩ free_nil
    · next m moved =>
      dsimp only
      split
      · next two => exact hValue _ _ _ ⟨e0, there, .inr ⟨m, moved, two, rfl, rfl⟩⟩ (free_map fun _ _ => rfl)
      · split
        · exact mkEdge_blocks (.free (moved_free (by assumption))) trivial
        · exact edges_nil

/-! ## A point's row -/

/-- **Each operation of an edge is of an expression the point's row evaluates or
of a counted binder's step**, and none takes a call's result. -/
theorem symEdges_blocks (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt) :
    Edges (Evaluates prm sp src (PointReads prm sp src f pt)) (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact edges_nil
  · next s0 hs =>
    dsimp only
    split
    · next es i second stage =>
      exact (listEdges_blocks prm sp src (scopeReads prm sp src f pt.pos) _ es i second).mono fun _ =>
        Evaluates.mono fun _ _ ⟨e0, there, h⟩ => ⟨s0, hs, .inl ⟨es, i, second, e0, stage, there, h⟩⟩
    · next staged =>
      have stage : listStage? prm src f.name s0.stmt pt.phase = none :=
        Option.eq_none_iff_forall_ne_some.2 fun ⟨es, i, second⟩ h => staged es i second h
      split
      · next none_ =>
        exact (stmtEdges_blocks prm sp src s0.stmt (scopeReads prm sp src f pt.pos) _).mono fun _ =>
          Evaluates.mono fun _ _ ⟨zero, h⟩ => ⟨s0, hs, .inr ⟨stage, .inl ⟨none_, zero, h⟩⟩⟩
      · next m moves =>
        split
        · split
          · intro e he
            obtain rfl := List.mem_singleton.1 he
            exact ⟨.free (moved_free (by assumption)), trivial⟩
          · exact edges_nil
        · next other =>
          split
          · next second =>
            intro e he
            obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
            obtain ⟨inner, post⟩ := ((stmtEdges_blocks (f := f) (pt := { pt with phase := 0 }) prm sp src m.stmt
              (heldReads m pt.pos (scopeReads prm sp src f pt.pos)) _).mono
                (E' := Evaluates prm sp src (PointReads prm sp src f pt)) fun _ =>
              Evaluates.mono fun _ _ ⟨_, h⟩ =>
                ⟨s0, hs, .inr ⟨stage, .inr ⟨m, moves, eq_of_beq second, h⟩⟩⟩) e0 mem
            split
            · next c eq =>
              rw [eq] at post
              exact ⟨inner, rowFree_append post (free_map fun _ _ => rfl)⟩
            · next eq => exact ⟨.append inner (.free (free_map fun _ _ => rfl)), by simp [eq, After]⟩
          · exact (stmtEdges_blocks prm sp src m.stmt (heldReads m pt.pos (scopeReads prm sp src f pt.pos)) _).mono
              fun _ => Evaluates.mono fun _ _ ⟨zero, _⟩ => (other (by rw [zero]; rfl)).elim

#print axioms symEdges_blocks

end Kernel.DescribeProof.RowBlocks
