import Whitefoot.DescribeProof.Forms.Names
import Whitefoot.DescribeProof.Forms.Simple

/-!
# The forms of a statement that write a value (part L8, #2000)

An assignment evaluates its right side, finds its target and writes there, and
a delivery writes the binding of the initializer it is in. The act that writes
names the value the first walk gave, which the target's acts keep
(`rootless_kept`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof.Formed

section Place

variable {σ : StateSetting}

/-- The act that writes at a place names the place as its walk does. -/
theorem writing_place {q : PlaceAt} {v ver : String} {act : Act σ} (h : q.writing v ver = some act) :
    ∃ path, path ∈ q.paths ∧ act.place? = some path := by
  cases through : q.through with
  | some ref =>
    simp only [PlaceAt.writing, through, Option.some.injEq] at h
    subst h
    exact ⟨⟨.through ref, q.path⟩, by simp [PlaceAt.paths, through], rfl⟩
  | none =>
    cases root : q.root with
    | none => simp [PlaceAt.writing, through, root] at h
    | some r =>
      simp only [PlaceAt.writing, through, root, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨⟨.root r, q.path⟩, by simp [PlaceAt.paths, root], rfl⟩

theorem writing_written {q : PlaceAt} {x ver : String} {act : Act σ} (writes : q.writing x ver = some act)
    {st : State σ} {a : ArrivalAt σ} {v : SValuation} {p : Place} (is : q.Is st a v p) {h : Held}
    (value : contentIn (evalAll σ v st) (st.canon x) = some h) : WrittenAt st v a p (some h) act := by
  cases through : q.through with
  | some ref =>
    simp only [PlaceAt.writing, through, Option.some.injEq] at writes
    subst writes
    exact ⟨is.2 ref through, by simp [WriteGives, value]⟩
  | none =>
    cases root : q.root with
    | none => simp [PlaceAt.writing, through, root] at writes
    | some r =>
      simp only [PlaceAt.writing, through, root, Option.map_some, Option.some.injEq] at writes
      subst writes
      exact ⟨is.1 r root, by simp [WriteGives, value]⟩

end Place

section Writing

variable {R : Reader} {src : SourceProgram} {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pt : SourcePt} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {name : String} {pos : SPos} {caller : Option ActId}

/-- A target found and written with a value an earlier act named. -/
theorem does_target (row : AtRow R src env m prior s f st0 strand fn pt pi rd fuel) {p : Tree}
    (inside : p ∈ pi.stmt.own) (place : p.prod = "place") {tag v : String} {ws done : List (Act (R.setting src))}
    (gives : targetActs rd fuel tag v p = some ws) (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ ws)) {h : Held}
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) = some h)
    {Post : Store → Control SourcePt → Prop} {next : Row SourcePt}
    (rest : ∀ b out, Along R src m prior s f st0 inputs (done ++ ws) b out →
      Does strand.reach Post (R.SiteReached src) next b.store) :
    Does strand.reach Post (R.SiteReached src)
      (withPlace (R.params src) (R.source src) f.act rd.names fuel p fun q => .write q h next) a.store := by
  cases found : placeActs rd tag fuel p with
  | none => simp [targetActs, found] at gives
  | some r =>
    obtain ⟨as, q⟩ := r
    cases writes : q.writing (σ := R.setting src) v tag with
    | none => simp [targetActs, found, writes] at gives
    | some act =>
      have eq : as ++ [act] = ws := by simpa [targetActs, found, writes] using gives
      subst eq
      have edge : OnEdge R src f st0 (done ++ as ++ [act]) := by
        rw [List.append_assoc]
        exact edge
      have formed : st0.actsFormed (done ++ as) = true := by
        obtain ⟨after, mem⟩ := edge.before
        exact row.formed _ after mem
      rw [actsFormed_append, Bool.and_eq_true] at formed
      refine does_place row.expressions row.ready row.at_ row.fn_ row.reads inside place found along edge.before
        (fun _ => ?_) fun h' b out along' walked is => ?_
      · obtain ⟨path, mem, used⟩ := writing_place writes
        exact ⟨act, path, mem, used, edge⟩
      · refine does_write row.writes row.ready row.plain along' edge (fun there w holds covers => ?_)
          fun c last along'' _ => ?_
        · refine writing_written writes (is w holds covers there) ?_
          rw [applyAll_append] at covers ⊢
          exact rootless_kept row.laws walked (acts_wellFormed row.laws row.wellFormed formed.1) formed.2
            (place_rootless found) value w holds covers
        · refine rest c last ?_
          rw [← List.append_assoc]
          exact along''

/-! ## An assignment of an expression's value -/

theorem set_takes (row : AtRow R src env m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel)
    (kind : pi.stmt.prod = "set_stmt") {p e : Tree} (target : pi.stmt.kids.find? (·.prod == "place") = some p)
    (within : p ∈ pi.stmt.own) (place : p.prod = "place") (expr : pi.stmt.kids.find? (·.prod == "expr") = some e)
    (inside : WalkedIn pi.stmt e) (update : updateOf (R.params src) (R.source src) pi.stmt = none)
    (call : callOf (R.params src) (R.source src) e = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) e = none)
    (object : objectOf (R.params src) (R.source src) e = none)
    (begun : Along R src m prior s f st0 inputs [] a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      s!"{pos}.{0} {"value"}" e with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, test, kind, target, expr, declared, object, gives, Option.getD_none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
  | some found =>
    obtain ⟨acts, v⟩ := found
    cases writes : targetActs rd fuel s!"{pos}.{0} {"written"}" v p with
    | none =>
      refine absurd ?_ row.some_
      simp only [stmtEdges, test, kind, target, expr, declared, object, gives, writes, Option.getD_none,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    | some ws =>
      have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, caller⟩ pi.stmt rd
          fuel = mkEdge fn ⟨name, pos, 0, caller⟩ [] 0 (followingWith fn.body pos) (acts ++ ws) none [] := by
        simp only [stmtEdges, test, kind, target, expr, declared, object, gives, writes, Option.getD_none,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have edge_ : OnEdge R src f st0 (acts ++ ws) :=
        onEdge_of_made (fun e mem => row.listed e (by rw [edges]; exact mem)) (by rw [← edges]; exact row.some_)
          (plain_append (expr_rootless gives).plain (target_rootless writes).plain)
      unfold Takes
      rw [edges]
      simp only [stmtRow, kind, target, expr, update, call, object, next, row.scope, row.fuels, BEq.rfl, ↓reduceIte]
      refine does_expr row.expressions row.ready row.at_ row.fn_ row.reads inside gives begun edge_.before ?_
      intro h b out along _ value
      refine does_target row within place writes along edge_ value fun c last along' => ?_
      exact does_edge (pt := ⟨name, pos, 0, caller⟩) row.named along' (.refl _) fun _ mem => mem

/-! ## A delivery to an initializer -/

theorem give_after_takes {phase : Nat}
    (row : AtRow R src env m prior s f st0 strand fn ⟨name, pos, phase, caller⟩ pi rd fuel)
    (kind : pi.stmt.prod = "give_stmt") (at_ : phase = 1 ∨ phase = 13) {q : SPos} {x : String} {e : Tree}
    (init : enclosingInit fn.body pos = some (q, x)) (expr : pi.stmt.kids.find? (·.prod == "expr") = some e)
    (begun : Along R src m prior s f st0 inputs [] a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, phase, caller⟩ pi rd fuel a.store := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  refine jump_takes row (target := followingWith fn.body q) ?_ ?_ begun
  · rcases at_ with rfl | rfl <;> simp only [stmtEdges, test, kind, init, Option.getD_none, Option.bind_some]
  · rcases at_ with rfl | rfl <;> simp [stmtRow, kind, init, expr]

theorem give_takes (row : AtRow R src env m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel)
    (kind : pi.stmt.prod = "give_stmt") {q : SPos} {x : String} {e : Tree}
    (init : enclosingInit fn.body pos = some (q, x)) (expr : pi.stmt.kids.find? (·.prod == "expr") = some e)
    (inside : WalkedIn pi.stmt e) (call : callOf (R.params src) (R.source src) e = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) e = none)
    (object : objectOf (R.params src) (R.source src) e = none)
    (begun : Along R src m prior s f st0 inputs [] a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      s!"{pos}.{0} {"value"}" e with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, test, kind, init, expr, declared, object, gives, Option.getD_none]
  | some found =>
    obtain ⟨acts, v⟩ := found
    have edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, caller⟩ pi.stmt rd
        fuel = mkEdge fn ⟨name, pos, 0, caller⟩ [] 0 (followingWith fn.body q)
          (acts ++ [.declare x (binderName x q) v s!"{pos}.{0} {"version"}"]) none [] := by
      simp only [stmtEdges, test, kind, init, expr, declared, object, gives, Option.getD_none]
    have edge_ : OnEdge R src f st0 (acts ++ [.declare x (binderName x q) v s!"{pos}.{0} {"version"}"]) :=
      onEdge_of_made (fun e mem => row.listed e (by rw [edges]; exact mem)) (by rw [← edges]; exact row.some_)
        (plain_append (expr_rootless gives).plain (plain_cons rfl plain_nil))
    unfold Takes
    rw [edges]
    simp only [stmtRow, kind, init, expr, call, object, row.scope, row.fuels, Nat.reduceBEq, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    refine does_expr row.expressions row.ready row.at_ row.fn_ row.reads inside gives begun edge_.before ?_
    intro h b out along _ value
    refine does_write row.writes row.ready row.plain along edge_
      (fun _ => declares along (expr_rootless gives) (binder_own _ _) value) fun c last along' _ => ?_
    exact does_edge (pt := ⟨name, pos, 0, caller⟩) row.named along' (.refl _) fun _ mem => mem

/-! ## A branch on a condition's value -/

variable (R src fn) in
/-- What a conditional's row does with its condition's value (`stmtRow`). -/
def branchRow (act : ActId) (P : SourcePt) (blocks : Nat) (first other next : Option Arrival) (h : Held) :
    Row SourcePt :=
  match h with
  | .owned (.agg false 1 .nil) => edge (fun q _ => q) (R.params src) posInfo fn act P.pos P.phase [] first
  | .owned (.agg false 0 .nil) =>
    if blocks ≥ 2 then edge (fun q _ => q) (R.params src) posInfo fn act P.pos P.phase [] other
    else edge (fun q _ => q) (R.params src) posInfo fn act P.pos P.phase [] next
  | _ => .outside "a condition that is no Bool"

/-- The two edges of a conditional, on the value `v` of its condition. -/
theorem does_branch {P : SourcePt} (row : AtRow R src env m prior s f st0 strand fn P pi rd fuel)
    {acts : List (Act (R.setting src))} {v yes no : String} {blocks : Nat} {first other next : Option Arrival}
    {es : List (SymEdge (R.setting src))}
    (made : ∀ e ∈ mkEdge fn P [] 0 first (acts ++ [.branch v true yes]) none [] ++
      mkEdge fn P [] 1 (if blocks ≥ 2 then other else next) (acts ++ [.branch v false no]) none [], e ∈ es)
    (typed : (st0.applyAll acts).tyOf ((st0.applyAll acts).canon v) = some (R.setting src).truth)
    (along : Along R src m prior s f st0 inputs acts a held) {h : Held}
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll acts) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll acts)) ((st0.applyAll acts).canon v) = some h) :
    Does strand.reach (Went R src m prior s f st0 inputs es) (R.SiteReached src)
      (branchRow R src fn f.act P blocks first other next h) a.store := by
  revert value
  unfold branchRow
  split <;> intro value
  · exact does_edge row.named (along.step (taken_branch (truth := true) typed value)) (.refl _) fun e mem =>
      made e (List.mem_append_left _ mem)
  · have went : Does strand.reach (Went R src m prior s f st0 inputs es) (R.SiteReached src)
        (edge (fun q _ => q) (R.params src) posInfo fn f.act P.pos P.phase []
          (if blocks ≥ 2 then other else next)) a.store :=
      does_edge row.named (along.step (taken_branch (truth := false) typed value)) (.refl _) fun e mem =>
        made e (List.mem_append_right _ mem)
    split
    · next many => rwa [ite_eq_left many] at went
    · next few => rwa [ite_eq_right few] at went
  · exact does_outside fun owner => absurd owner (by decide +kernel)

/-- A row that evaluates a condition and branches on it. -/
theorem condition_takes {P : SourcePt} (row : AtRow R src env m prior s f st0 strand fn P pi rd fuel) {c : Tree}
    (inside : WalkedIn pi.stmt c) {tag v yes no : String} {acts : List (Act (R.setting src))}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel tag c =
      some (acts, v)) {blocks : Nat} {first other next : Option Arrival}
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn P pi.stmt rd fuel =
      mkEdge fn P [] 0 first (acts ++ [.branch v true yes]) none [] ++
        mkEdge fn P [] 1 (if blocks ≥ 2 then other else next) (acts ++ [.branch v false no]) none [])
    (steps : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo P f.act fn pi =
      withExpr (R.params src) (R.source src) f.act rd.names fuel c
        (branchRow R src fn f.act P blocks first other next))
    (typed : (st0.applyAll acts).tyOf ((st0.applyAll acts).canon v) = some (R.setting src).truth)
    (begun : Along R src m prior s f st0 inputs [] a held) :
    Takes R src m prior s f st0 inputs strand fn P pi rd fuel a.store := by
  have edge_ : OnEdge R src f st0 acts := by
    cases left : mkEdge fn P [] 0 first (acts ++ [.branch v true yes]) none [] with
    | cons e es =>
      refine OnEdge.before (onEdge_of_made (fn := fn) (acts := acts ++ [.branch v true yes])
        (pt := P) (established := []) (k := 0) (target := first) (owns := []) (fun e mem => row.listed e ?_)
        (by rw [left]; exact List.cons_ne_nil _ _)
        (plain_append (expr_rootless gives).plain (plain_cons rfl plain_nil)))
      rw [edges]
      exact List.mem_append_left _ mem
    | nil =>
      refine OnEdge.before (onEdge_of_made (fn := fn) (acts := acts ++ [.branch v false no])
        (pt := P) (established := []) (k := 1) (target := if blocks ≥ 2 then other else next) (owns := [])
        (fun e mem => row.listed e ?_) (fun none_ => row.some_ ?_)
        (plain_append (expr_rootless gives).plain (plain_cons rfl plain_nil)))
      · rw [edges]
        exact List.mem_append_right _ mem
      · rw [edges, left, none_]
        rfl
  unfold Takes
  rw [edges, steps]
  refine does_expr row.expressions row.ready row.at_ row.fn_ row.reads inside gives begun edge_ ?_
  intro h b out along _ value
  exact does_branch row (fun _ mem => mem) typed along value

theorem if_takes (row : AtRow R src env m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel)
    (kind : pi.stmt.prod = "if_stmt") {c : Tree} (expr : pi.stmt.kids.find? (·.prod == "expr") = some c)
    (inside : WalkedIn pi.stmt c) (call : callOf (R.params src) (R.source src) c = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) c = none)
    (object : objectOf (R.params src) (R.source src) c = none)
    (typed : ∀ tag acts v, exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      tag c = some (acts, v) →
        (st0.applyAll acts).tyOf ((st0.applyAll acts).canon v) = some (R.setting src).truth)
    (begun : Along R src m prior s f st0 inputs [] a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store := by
  have form : valueForm? pi.stmt = none := by simp [valueForm?, kind]
  have test : testKind? pi.stmt = some "if_stmt" := by simp [testKind?, form, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      s!"{pos}.{0} {"condition"}" c with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, test, form, expr, declared, gives, Option.getD_none, Option.getD_some]
  | some found =>
    obtain ⟨acts, v⟩ := found
    refine condition_takes row inside gives (first := enterWith fn.body pos 0) (other := enterWith fn.body pos 1)
      (next := followingWith fn.body pos) (blocks := (blocksOf pi.stmt).length)
      (yes := s!"{pos}.{0} {"true"}") (no := s!"{pos}.{0} {"false"}") ?_ ?_ (typed _ _ _ gives) begun
    · simp only [stmtEdges, test, form, expr, declared, gives, Option.getD_none, Option.getD_some]
    · simp only [stmtRow, kind, expr, call, object, next, row.scope, row.fuels, BEq.rfl, ↓reduceIte] <;> rfl

/-- A binding whose initializer is a conditional, which has a block for each
way. -/
theorem value_if_takes (row : AtRow R src env m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel)
    (kind : pi.stmt.prod = "let_stmt") (bound : formOf pi.stmt = none) {w : Tree}
    (form : valueForm? pi.stmt = some w) (test : w.prod = "value_if") (blocks : 2 ≤ (blocksOf w).length) {c : Tree}
    (expr : w.kids.find? (·.prod == "expr") = some c)
    (inside : WalkedIn pi.stmt c) (call : callOf (R.params src) (R.source src) c = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) c = none)
    (object : objectOf (R.params src) (R.source src) c = none)
    (typed : ∀ tag acts v, exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      tag c = some (acts, v) →
        (st0.applyAll acts).tyOf ((st0.applyAll acts).canon v) = some (R.setting src).truth)
    (begun : Along R src m prior s f st0 inputs [] a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store := by
  have test' : testKind? pi.stmt = some "if_stmt" := by simp [testKind?, form, test]
  have next : pi.next = followingWith fn.body pos := row.next
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      s!"{pos}.{0} {"condition"}" c with
  | none =>
    refine absurd ?_ row.some_
    simp only [stmtEdges, test', form, expr, declared, gives, Option.getD_some]
  | some found =>
    obtain ⟨acts, v⟩ := found
    refine condition_takes row inside gives (first := enterWith fn.body pos 0) (other := enterWith fn.body pos 1)
      (next := followingWith fn.body pos) (blocks := 2)
      (yes := s!"{pos}.{0} {"true"}") (no := s!"{pos}.{0} {"false"}") ?_ ?_ (typed _ _ _ gives) begun
    · simp only [stmtEdges, test', form, expr, declared, gives, Option.getD_some, ge_iff_le, blocks,
        Nat.le_refl, ↓reduceIte]
    · simp only [stmtRow, kind, bound, form, test, expr, call, object, next, row.scope, row.fuels, BEq.rfl,
        ↓reduceIte] <;> rfl

end Writing

end FormsProof

end Kernel
