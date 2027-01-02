module

public import Whitefoot.DescribeProof.DeclaredCalls
public import Whitefoot.DescribeProof.RootTypes.Shapes
public import Whitefoot.DescribeProof.RootTypes.Fuel
public import Whitefoot.DescribeProof.RootTypes.Calls
public import Whitefoot.DescribeProof.RootTypes.Wants

/-!
# What the source types in a row (#2031)

`RowTypes` says, of the tree of a statement a row carries out, which value each
binding takes and that the source gives the binding that value's type. The
tree is the source's, or, at the second row of a statement that moves a part,
the one that reads the held values (`Back`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
  {q pos : SPos} {m : PartMove} {P : Prop} {rd : ActReads σ}

/-- The source gives the binding `r` of the function the type `ty`. -/
structure Bound (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (r : String) (ty : σ.Ty) :
    Prop where
  root : r ∈ bindingRoots f
  typed : Fixed prm sp src f r ty

/-- The row of the function `caller` reads the expression `e` with the type
`ty`, which is its callee's declared result where it is a call of a function a
declaration names. -/
structure Evals (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (P : Prop)
    (rd : ActReads σ) (B : String → Option σ.Ty) (e : Tree) (ty : σ.Ty) : Prop where
  typed : P → ExprTyped prm src rd B e
  reads : rd.exprTy e = some ty
  called : ∀ ck d, e.kids = [.node "call" ck] → calledDecl prm sp src caller (.node "call" ck) = some d →
    d.resultTy = ty

/-! ## The declaration a call names -/

/-- What the reads of a row are. `P` says that the types of the values it holds
are known, which its evaluations need and what a call returns does not. -/
structure RowReads (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (q : SPos) (m : PartMove)
    (P : Prop) (rd : ActReads σ) : Prop where
  exprs : ∀ e, rd.exprTy e = sp.exprTy f q (m.written e)
  atoms : HeldAtoms m.held
  walks : P → WalkReads prm sp src f q m rd

/-- A call whose parts are read back has the same results. -/
theorem results_written (atoms : HeldAtoms m.held) {caller : String} (ck : List Tree) :
    listResults prm sp src caller (.node "expr" [.node "call" (ck.map m.written)]) =
      listResults prm sp src caller (.node "expr" [.node "call" ck]) := by
  rw [results_shape, results_shape, leaf_back atoms, leaf_back atoms, resolve_written atoms, instance_written atoms]

theorem named_fn {src : Source} {name : String} {g : SourceFn} (h : src.fn? name = some g) : g.name = name := by
  unfold Source.fn? at h
  exact eq_of_beq (by have is := List.find?_some h; exact is)

theorem callOf_decl {caller : String} {e : Tree} {g : SourceFn} {as : List (String × Tree)}
    (h : callOf prm src e = some (g, as)) :
    ∃ ck, e.kids = [.node "call" ck] ∧ calledDecl prm sp src caller (.node "call" ck) = sp.declared g.name := by
  unfold callOf at h
  split at h
  · next ck hk =>
    split at h
    · cases h
    · split at h
      · next name res =>
        obtain ⟨g', found, e'⟩ := Option.map_eq_some_iff.1 h
        cases e'
        refine ⟨ck, hk, ?_⟩
        unfold calledDecl
        rw [res, named_fn found]
      · cases h
  · cases h

theorem declared_decl {caller : String} {e : Tree} {dc : DeclaredCall σ}
    (h : declaredCall? prm sp src caller e = some dc) :
    ∃ ck, e.kids = [.node "call" ck] ∧ calledDecl prm sp src caller (.node "call" ck) = some dc.decl := by
  rcases declared_cases h with ⟨g, as, d, called, found, rfl⟩ | ⟨t, as, d, _, inst, found, rfl⟩ |
    ⟨ck, row, d, _, _, _, hk, _, res, found, rfl⟩
  · obtain ⟨ck, hk, same⟩ := callOf_decl (sp := sp) (caller := caller) called
    exact ⟨ck, hk, same.trans found⟩
  · obtain ⟨ck, n, hk, _, res, at_⟩ := instance_shape inst
    refine ⟨ck, hk, ?_⟩
    unfold calledDecl
    rw [res]
    show (instanceAt prm caller (.node "call" ck)).bind _ = _
    rw [at_]
    exact found
  · refine ⟨ck, hk, ?_⟩
    unfold calledDecl
    rw [res]
    exact found

theorem info_result {value : String → Tree → Option (List (Act σ) × String)} {dc : DeclaredCall σ}
    {nm : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoBy value dc nm result site = some (acts, info)) :
    info.result = result ∧ info.resultTy = dc.decl.resultTy := by
  unfold callInfoBy at h
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  exact ⟨rfl, rfl⟩

/-- A call's arguments' acts give the state no root. -/
theorem info_each {P : Act σ → Prop} {value : String → Tree → Option (List (Act σ) × String)}
    (each : ∀ name a, Formed.Gives (value name a) fun x => ∀ act ∈ x.1, P act) {dc : DeclaredCall σ}
    {nm : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoBy value dc nm result site = some (acts, info)) : ∀ act ∈ acts, P act := by
  unfold callInfoBy at h
  obtain ⟨parts, made, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  have all := Formed.gives_mapM (P := fun y : String × List (Act σ) × String × Bool => ∀ act ∈ y.2.1, P act) dc.args
    (fun x _ => Formed.gives_bind (Formed.gives_any _) fun _ _ =>
      Formed.gives_bind (each _ _) fun _ h' => Formed.gives_some h') parts made
  intro act mem
  obtain ⟨y, hy, mem⟩ := List.mem_flatMap.mp mem
  exact all y hy act mem

theorem info_rootless {value : String → Tree → Option (List (Act σ) × String)}
    (each : ∀ name a, Formed.Gives (value name a) fun x => Formed.Rootless x.1) {dc : DeclaredCall σ}
    {nm : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoBy value dc nm result site = some (acts, info)) : Formed.Rootless acts := by
  exact info_each (P := fun a => Formed.rooting a = false) each h

/-- A starting call's acts, with the name and the declared type of its result. -/
theorem start_decl {caller : String} {fuel : Nat} {e : Tree} {nm : String → String} {result site : String}
    {acts : List (Act σ)} {info : CallInfo σ}
    (h : startCall prm sp src caller rd fuel e nm result site = some (acts, info)) :
    info.result = result ∧ Formed.Rootless acts ∧ ∃ ck d, e.kids = [.node "call" ck] ∧
      calledDecl prm sp src caller (.node "call" ck) = some d ∧ info.resultTy = d.resultTy := by
  unfold startCall at h
  obtain ⟨⟨callee, args⟩, called, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, found, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨acts', info'⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, h⟩ := guarded h
  cases h
  obtain ⟨r1, r2⟩ := info_result made
  refine ⟨r1, info_rootless (fun _ _ _ h => Formed.atom_rootless h) made, ?_⟩
  rcases started_cases called with ⟨g, spawns, rfl⟩ | ⟨t, as, _, inst, rfl, _⟩
  · unfold spawnOf at spawns
    split at spawns
    · next ck spawned =>
      have hk : e.kids = [.node "call" ck] := by
        unfold spawnCall? at spawned
        split at spawned
        · next hk =>
          split at spawned
          · cases spawned
            exact hk
          · cases spawned
        · cases spawned
      split at spawns
      · next name res =>
        obtain ⟨g', fn, e'⟩ := Option.map_eq_some_iff.1 spawns
        cases e'
        refine ⟨ck, d, hk, ?_, r2⟩
        unfold calledDecl
        rw [res, ← named_fn fn]
        exact found
      · cases spawns
    · cases spawns
  · obtain ⟨ck, n, hk, _, res, at_⟩ := startInstance_shape inst
    refine ⟨ck, d, hk, ?_, r2⟩
    unfold calledDecl
    rw [res]
    show (instanceAt prm caller (.node "call" ck)).bind _ = _
    rw [at_]
    exact found

/-! ## What a row's tree is to the source's -/

theorem let_form {s : Tree} (is : s.prod = "let_stmt") {o : String × String} (h : formOf s = some o) :
    o = ("let_stmt", o.2) := by
  obtain ⟨l, rfl⟩ := node_of is (by decide)
  unfold formOf at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | exact absurd ‹("let_stmt" : String) = "atom"› (by decide)
    | exact absurd ‹("let_stmt" : String) = "psuffix"› (by decide)
    | exact absurd ‹("let_stmt" : String) = "call"› (by decide)
    | (cases h <;> rfl)

/-- The place a scrutinee names is one of the tree's own. -/
theorem through_place {t c p : Tree} (R : Root t) (own : Own t c) (h : scrutineeThrough? c = some p) :
    Own t p ∧ p.prod = "place" := by
  unfold scrutineeThrough? at h
  split at h
  · next a p' hk =>
    cases h
    have own1 := own.kid R (y := .node "atom" [.node "borrow_expr" [a, p]]) (by rw [hk]; exact List.mem_cons_self)
      (show "atom" ∈ exprNames by decide)
    have own2 := own1.kid R (y := .node "borrow_expr" [a, p]) List.mem_cons_self
      (show "borrow_expr" ∈ exprNames by decide)
    have is := borrow_place (own2.derived R).self
    exact ⟨own2.kid R (List.mem_cons_of_mem _ List.mem_cons_self) (by rw [is]; decide), is⟩
  · next p' _ hk =>
    split at h
    · next both =>
      cases h
      have is := eq_of_beq (Bool.and_eq_true_iff.1 both).1
      have own1 := own.kid R (y := .node "atom" [p]) (by rw [hk]; exact List.mem_cons_self)
        (show "atom" ∈ exprNames by decide)
      exact ⟨own1.kid R List.mem_cons_self (by rw [is]; decide), is⟩
    · cases h
  · cases h

/-- The place a scrutinee names is typed where the scrutinee is. -/
theorem dispatched_typed {t c : Tree} (R : Root t) (own : Own t c) (is : c.prod = "expr") :
    dispatchedExpr c ∈ typedTrees t := by
  unfold dispatchedExpr
  cases h : scrutineeThrough? c with
  | none => exact Listed.trees_expr own is
  | some p =>
    obtain ⟨own, place⟩ := through_place R own h
    exact Listed.trees_place own place

theorem refill_mem {is : Tree → Bool} {x : Tree} : ∀ ks ns : List Tree, x ∈ refill is ks ns → x ∈ ks ∨ x ∈ ns
  | [], ns, h => by
    simp only [refill] at h
    exact .inl h
  | k :: ks, [], h => by
    simp only [refill] at h
    exact .inl h
  | k :: ks, n :: ns, h => by
    simp only [refill] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr List.mem_cons_self
      · exact (refill_mem ks ns h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl List.mem_cons_self
      · exact (refill_mem ks (n :: ns) h).imp (List.mem_cons_of_mem _) id

theorem picked_prod {q : String} (l : List Tree) {k : Tree} (hk : k.prod = q) :
    ((l.find? (·.prod == q)).getD k).prod = q := by
  cases h : l.find? (·.prod == q) with
  | none => exact hk
  | some x =>
    have same := List.find?_some h
    exact eq_of_beq same

/-- The expression a match dispatches on is no read of a held offset, in the
statement with other expressions as in the source's. -/
theorem row_unsaved {s : Tree} (fit : Each Fit s) {es' : List Tree} (all : ∀ e' ∈ es', Unsaved e')
    (kind : (testKind? (.node s.prod (withRowExprs s es').kids)).getD s.prod = "match_stmt") {c : Tree}
    (found : (matched (.node s.prod (withRowExprs s es').kids)).kids.find? (·.prod == "expr") = some c) :
    Unsaved c := by
  have from_ : ∀ l : List Tree, (∀ k ∈ l, Each Fit k) → ∀ c ∈ refill (·.prod == "expr") l es', Unsaved c :=
    fun l hl c hc => (refill_mem _ _ hc).elim (fun h => unsaved_fit (hl c h)) (all c)
  have mem := List.mem_of_find?_eq_some found
  have shape := matched_kind (s := .node s.prod (withRowExprs s es').kids) kind
  unfold matched at mem shape
  cases v : valueForm? (.node s.prod (withRowExprs s es').kids) with
  | none =>
    rw [v] at mem shape
    have shape : s.prod = "match_stmt" ∨ s.prod = "value_match" := shape
    have mem : c ∈ (withRowExprs s es').kids := mem
    unfold withRowExprs at mem
    have mem : c ∈ refill (·.prod == "expr") s.kids es' := by
      rcases shape with is | is <;> rw [is] at mem <;> exact mem
    exact from_ _ (fun k hk => fit.kid hk) c mem
  | some t =>
    rw [v] at mem
    have mem : c ∈ t.kids := mem
    obtain ⟨is, ht, right⟩ := value_right v
    have is : s.prod = "let_stmt" := is
    have ht : t ∈ (withRowExprs s es').kids := ht
    unfold withRowExprs at ht
    rw [is] at ht
    obtain ⟨k, hk, same⟩ := List.mem_map.1 (show t ∈ s.kids.map _ from ht)
    have kf := fit.kid hk
    subst same
    revert mem right
    split
    · next call =>
      intro _ right
      rw [picked_prod _ (eq_of_beq call)] at right
      exact absurd right (by decide)
    · split
      · intro mem _
        exact from_ _ (fun x hx => kf.kid hx) c mem
      · split
        · next place =>
          intro _ right
          rw [picked_prod _ (eq_of_beq place)] at right
          exact absurd right (by decide)
        · intro mem _
          exact unsaved_fit (kf.kid mem)

/-- So it is in the statement a second row carries out. -/
theorem second_unsaved {scope : List (String × String)} {s : Tree} (e : partMove? scope s = some m) (all : ∀ e ∈ rowExprs s, Written e)
    (fit : Each Fit s) (kind : (testKind? m.stmt).getD m.stmt.prod = "match_stmt") {c : Tree}
    (found : (matched m.stmt).kids.find? (·.prod == "expr") = some c) : Unsaved c := by
  obtain ⟨_, _, stmt, _, _, unsaved⟩ := partMove_restored e all
  rw [stmt] at kind found
  exact row_unsaved fit unsaved kind found

/-- The tree `s` a row carries out at the statement `s0` is the source's, once
the held values' moves are written back. -/
structure Back (s0 : Tree) (m : PartMove) (s : Tree) : Prop where
  atoms : HeldAtoms m.held
  prod : s.prod = s0.stmt.prod
  kids : s0.stmt.kids = s.kids.map m.written
  plain : (∀ t, m.written t = t) ∨ ∃ e ∈ rowExprs s0.stmt, ∃ a ∈ operandsOf e, (movedPart? a).isSome = true
  whole : (∀ t, m.written t = t) ∨ ((testKind? s).getD s.prod = "match_stmt" → ∀ c,
    (matched s).kids.find? (·.prod == "expr") = some c → Unsaved c)

variable {s0 s : Tree}

/-- The expression a match dispatches on is no read of a held offset. -/
theorem Back.unsaved (b : Back s0 m s) (fit : Each Fit s0.stmt) (kind : (testKind? s).getD s.prod = "match_stmt")
    {c : Tree} (found : (matched s).kids.find? (·.prod == "expr") = some c) : Unsaved c := by
  rcases b.whole with same | all
  · have kids : s.kids = s0.stmt.kids := by rw [b.kids, map_same fun k _ => same k]
    have inside : ∀ k ∈ s.kids, Each Fit k := fun k hk => fit.kid (by rw [← kids]; exact hk)
    have mem := List.mem_of_find?_eq_some found
    unfold matched at mem
    cases v : valueForm? s with
    | none =>
      rw [v] at mem
      exact unsaved_fit (inside c mem)
    | some t =>
      rw [v] at mem
      exact unsaved_fit ((inside t (value_right v).2.1).kid mem)
  · exact all kind c found

theorem Back.find (b : Back s0 m s) {n : String} {k : Tree} (h : s.kids.find? (·.prod == n) = some k) :
    s0.stmt.kids.find? (·.prod == n) = some (m.written k) := by
  rw [b.kids, find_back b.atoms, h] <;> rfl

theorem Back.inner (b : Back s0 m s) {n : String} {k e : Tree} (atom : k.prod ≠ "atom") (callee : k.prod ≠ "callee")
    (h : k.kids.find? (·.prod == n) = some e) : (m.written k).kids.find? (·.prod == n) = some (m.written e) := by
  rw [kids_back atom callee, find_back b.atoms, h] <;> rfl

/-- What the source says of the statement a row carries out. `B` gives the
type of each name the row reads. -/
structure RowTypes (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (pos : SPos) (P : Prop) (rd : ActReads σ) (B : String → Option σ.Ty) (s : Tree) :
    Prop where
  lets : s.prod = "let_stmt" → ∀ k x rest rhs e, s.kids = k :: .leaf x :: rest →
    s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs → rhs.kids.find? (·.prod == "expr") = some e →
    ∃ ty, Evals prm sp src f.name P rd B e ty ∧ Bound prm sp src f (binderName x.text pos) ty
  outcome : s.prod = "let_stmt" → ∀ e, propagated? s = some e → ∃ ty x u, Evals prm sp src f.name P rd B e ty ∧
    bindsAfter s = [x] ∧ pathTy σ ty [.payload "Ok" "value"] = some u ∧ Bound prm sp src f (binderName x pos) u
  listed : s.prod = "let_stmt" → (formOf s).any (·.2 == "tuple") = true → ∀ c rs,
    s.kids.find? (·.prod == "call") = some c → listResults prm sp src f.name (.node "expr" [c]) = some rs →
    ∀ r x, (r, x) ∈ rs.zip (bindsAfter s) →
      ∃ ty u, Evals prm sp src f.name P rd B (.node "expr" [c]) ty ∧ pathTy σ ty [.field r] = some u ∧
        Bound prm sp src f (binderName x pos) u
  parts : s.prod = "let_stmt" → ∀ p, s.kids.find? (·.prod == "place") = some p →
    ∀ fb ∈ (s.kids.filter (·.prod == "fieldbind_list")).flatMap Tree.kids, ∀ fld y b,
      fb.kids = [.leaf fld, y, .leaf b] → ∃ t u, (P → PlaceTyped rd B p (some t)) ∧ pathTy σ t [.field fld.text] = some u ∧
        Bound prm sp src f (binderName b.text pos) u
  gives : s.prod = "give_stmt" → ∀ q x e, enclosingInit f.body pos = some (q, x) →
    s.kids.find? (·.prod == "expr") = some e →
    ∃ ty, Evals prm sp src f.name P rd B e ty ∧ Bound prm sp src f (binderName x q) ty
  arms : (testKind? s).getD s.prod = "match_stmt" → ∀ c, (matched s).kids.find? (·.prod == "expr") = some c →
    ∀ k arm, (armsOf s)[k]? = some arm → ∀ p ∈ armBinders arm, ∃ ty u, Evals prm sp src f.name P rd B (dispatchedExpr c) ty ∧
      pathTy σ ty [.payload (((firstLeaf? arm.kids).map (·.text)).getD "") p.1] = some u ∧
      if (scrutineeThrough? c).isSome then ∃ r, sp.refOf u = some r ∧ Bound prm sp src f (binderName p.2 (pos ++ [k])) r
      else Bound prm sp src f (binderName p.2 (pos ++ [k])) u
  dispatch : (testKind? s).getD s.prod = "match_stmt" → ∀ c, (matched s).kids.find? (·.prod == "expr") = some c →
    ∀ p, scrutineeThrough? c = some p → p.prod = "place"
  counted : s.prod = "for_stmt" → ∀ b lo hi x, s.kids.find? (·.prod == "for_binding") = some b →
    b.kids.filter (·.prod == "atom") = [lo, hi] → bindsIn s 0 = [x] →
    ∃ t u, (P → AtomTyped rd B lo ∧ AtomTyped rd B hi) ∧ rd.exprTy (atomExpr lo) = some t ∧
      rd.exprTy (atomExpr hi) = some u ∧
      Bound prm sp src f (hiddenName "lower" pos) t ∧ Bound prm sp src f (hiddenName "upper" pos) u ∧
      Bound prm sp src f (binderName x (pos ++ [0])) t
  atomic : s.prod = "atomic_stmt" → ∀ x p, (x, p) ∈ atomicTargets s → ∃ hty sty rty,
    rd.exprTy (placeExpr p) = some hty ∧ sp.stateOf hty = some sty ∧ sp.refOf sty = some rty ∧
      Bound prm sp src f (binderName x (pos ++ [0])) rty ∧ σ.referent rty = some sty
  unsaved : (testKind? s).getD s.prod = "match_stmt" → ∀ c, (matched s).kids.find? (·.prod == "expr") = some c → Unsaved c

section Row

variable (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
  (map : MapRead prm sp src f rootTy pageTy)
include reads laws hf map

theorem evals (w : RowReads prm sp src f q m P rd) {e : Tree} (mem : (q, m.written e) ∈ typedExprs f) {ty : σ.Ty}
    (h : sp.exprTy f q (m.written e) = some ty) : Evals prm sp src f.name P rd (nameTy sp f q m rootTy) e ty := by
  refine ⟨fun p => expr_typed reads laws hf map (w.walks p).types mem, (w.exprs e).trans h, fun ck d hk hd => ?_⟩
  obtain ⟨l, rfl⟩ := node_of ((written_prod w.atoms e).symm.trans (typed_prod _ mem)) (by decide)
  have hk : l = [.node "call" ck] := hk
  subst hk
  have e : m.written (.node "expr" [.node "call" ck]) = .node "expr" [.node "call" (ck.map m.written)] := by
    rw [written_one (p := "expr") _ (by decide) (by decide), written_node (p := "call") (by decide) (by decide)]
  rw [e] at mem h
  obtain ⟨t, e1, e2⟩ := map.expr mem (fixed_call q ((called_written w.atoms ck).trans hd))
  rw [h] at e2
  cases e1
  cases e2
  rfl

variable (here : pos ∈ fnPositions f) (hs : stmtAt f.body pos = some s0) (b : Back s0 m s)
  (w : RowReads prm sp src f pos m P rd)

omit laws map in
include here hs in
/-- An expression of the statement's own is typed at it. -/
theorem own_expr (other : s0.stmt.prod ∉ guardNames) (node : s0.stmt.prod ≠ "") {e : Tree} (own : Own s0.stmt e)
    (is : e.prod = "expr") : (pos, e) ∈ typedExprs f := by
  refine Listed.typed_at here hs ?_
  rw [Listed.no_guard node (no_when (stmt_derived reads hf hs) other)]
  exact Listed.trees_expr own is

include here hs b w

theorem back_lets (is : s.prod = "let_stmt") {k : Tree} {x : Tok} {rest : List Tree} {rhs e : Tree}
    (hk : s.kids = k :: .leaf x :: rest) (right : s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) :
    ∃ ty, Evals prm sp src f.name P rd (nameTy sp f pos m rootTy) e ty ∧ Bound prm sp src f (binderName x.text pos) ty := by
  have is0 : s0.stmt.prod = "let_stmt" := b.prod.symm.trans is
  have isRhs := found_prod right
  have right0 := b.find right
  have expr0 := b.inner (by rw [isRhs]; decide) (by rw [isRhs]; decide) expr
  have kids0 : s0.stmt.kids = m.written k :: .leaf x :: rest.map m.written := by
    rw [b.kids, hk, List.map_cons, List.map_cons, written_leaf]
  obtain ⟨R, _, own, isExpr, ty, typed, root⟩ := let_typed reads hf map.toMapGiven here hs is0 kids0 right0 expr0
  have mem := own_expr reads hf here hs (by rw [is0]; decide) (by rw [is0]; decide) own isExpr
  refine ⟨ty, evals reads laws hf map w mem typed, ?_, root⟩
  obtain ⟨k', x', o, shape, _, _, binds⟩ := name_after R is0 (List.mem_of_find?_eq_some right0)
    (by rw [found_prod right0]; decide)
  have same : x' = x := by
    have kids0 := kids0
    rw [shape] at kids0
    have e := (List.cons.inj (List.cons.inj kids0).2).1
    cases e
    rfl
  subst same
  refine introduced_root (e := (x'.text, binderName x'.text pos)) here hs (.inl ⟨?_, rfl⟩)
  rw [binds]
  exact List.mem_cons_self

omit reads laws hf map here hs w in
/-- Restoring held operands leaves the name of a single binding alone. -/
theorem single_back (is : s.prod = "let_stmt") {k x o : Tok} {rhs : Tree}
    (shape : s0.stmt = .node "let_stmt" [.leaf k, .leaf x, .leaf o, m.written rhs])
    (low : x.shape = .lower) (shaped : x.readable = true) : bindsAfter s = [x.text] := by
  obtain ⟨l, rfl⟩ := node_of is (by decide)
  have kids : [Tree.leaf k, .leaf x, .leaf o, m.written rhs] = l.map m.written := by
    rw [← show s0.stmt.kids = [Tree.leaf k, .leaf x, .leaf o, m.written rhs] by rw [shape]; rfl]
    exact b.kids
  obtain ⟨a1, l1, rfl, e1, kids⟩ := List.map_eq_cons_iff.1 kids.symm
  obtain ⟨a2, l2, rfl, e2, kids⟩ := List.map_eq_cons_iff.1 kids
  obtain ⟨a3, l3, rfl, e3, kids⟩ := List.map_eq_cons_iff.1 kids
  obtain ⟨a4, l4, rfl, e4, kids⟩ := List.map_eq_cons_iff.1 kids
  cases List.map_eq_nil_iff.1 kids
  rw [written_word b.atoms e1, written_word b.atoms e2, written_word b.atoms e3]
  exact let_binds (s0 := .node "let_stmt" [.leaf k, .leaf x, .leaf o, a4]) (rhs := a4)
    (stmt_same (show ("let_stmt" : String) ≠ "stmt" by decide)) low shaped

theorem back_outcome (is : s.prod = "let_stmt") {e : Tree} (h : propagated? s = some e) :
    ∃ ty x u, Evals prm sp src f.name P rd (nameTy sp f pos m rootTy) e ty ∧ bindsAfter s = [x] ∧
      pathTy σ ty [.payload "Ok" "value"] = some u ∧ Bound prm sp src f (binderName x pos) u := by
  have is0 : s0.stmt.prod = "let_stmt" := b.prod.symm.trans is
  obtain ⟨rhs, right, expr⟩ := Option.bind_eq_some_iff.1 h
  have isRhs := found_prod right
  have right0 := b.find right
  have expr0 := b.inner (by rw [isRhs]; decide) (by rw [isRhs]; decide) expr
  have R := root_of (stmt_derived reads hf hs)
  have mem0 := List.mem_of_find?_eq_some right0
  have rights : (m.written rhs).prod ∈ letRights := by
    rw [found_prod right0]
    decide
  obtain ⟨k, x, o, shape, low, shaped, binds⟩ := name_after R is0 mem0 rights
  have prop0 : propagated? s0.stmt = some (m.written e) := by
    unfold propagated?
    rw [right0]
    exact expr0
  have own := (right_own R is0 mem0 rights).kid R (List.mem_of_find?_eq_some expr0) (by rw [found_prod expr0]; decide)
  have mem := own_expr reads hf here hs (by rw [is0]; decide) (by rw [is0]; decide) own (found_prod expr0)
  obtain ⟨u, typed, root⟩ := map.binding here hs (b := binderName x.text pos)
    (ty := (sp.exprTy f pos (m.written e)).bind fun t => pathTy σ t [.payload "Ok" "value"]) (by
      unfold introduced
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
      simp [is0, prop0, binds])
  obtain ⟨ty, reads', path⟩ := Option.bind_eq_some_iff.1 typed
  refine ⟨ty, x.text, u, evals reads laws hf map w mem reads', ?_, path, ?_, root⟩
  · exact single_back b is shape low shaped
  · refine introduced_root (e := (x.text, binderName x.text pos)) here hs (.inl ⟨?_, rfl⟩)
    rw [binds]
    exact List.mem_cons_self

theorem back_gives (is : s.prod = "give_stmt") {q : SPos} {x : String} {e : Tree}
    (init : enclosingInit f.body pos = some (q, x)) (expr : s.kids.find? (·.prod == "expr") = some e) :
    ∃ ty, Evals prm sp src f.name P rd (nameTy sp f pos m rootTy) e ty ∧ Bound prm sp src f (binderName x q) ty := by
  have is0 : s0.stmt.prod = "give_stmt" := b.prod.symm.trans is
  have expr0 := b.find expr
  have R := root_of (stmt_derived reads hf hs)
  have own := (Own.self (t := s0.stmt) (by rw [is0]; decide)).kid R (List.mem_of_find?_eq_some expr0)
    (by rw [found_prod expr0]; decide)
  have mem := own_expr reads hf here hs (by rw [is0]; decide) (by rw [is0]; decide) own (found_prod expr0)
  obtain ⟨ty, typed, root⟩ := map.binding here hs (b := binderName x q) (ty := sp.exprTy f pos (m.written e)) (by
    unfold introduced
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
    simp [is0, init, expr0])
  exact ⟨ty, evals reads laws hf map w mem typed, init_root reads hf init, root⟩

omit reads laws hf map here hs w in
/-- The form of a `let` is the same. -/
theorem form_back (is : s.prod = "let_stmt") : formOf s = formOf s0.stmt := by
  obtain ⟨l, rfl⟩ := node_of is (by decide)
  obtain ⟨l0, e0⟩ := node_of (b.prod.symm.trans is) (by decide)
  have kids := b.kids
  rw [e0] at kids ⊢
  have kids : l0 = l.map m.written := kids
  subst kids
  match l with
  | [] => rfl
  | [k] => rfl
  | k :: .leaf t :: rest =>
    rw [List.map_cons, List.map_cons, written_leaf] <;> rfl
  | k :: .node p ks :: rest =>
    obtain ⟨p', l', e⟩ := node_back b.atoms p ks
    have same : p' = p := by
      have h := written_prod b.atoms (.node p ks)
      rw [e] at h
      exact h
    subst same
    rw [List.map_cons, List.map_cons, e]
    by_cases path : p' = "type_path"
    · subst path
      rfl
    · simp [formOf, path]

omit reads laws hf map here hs w in
theorem tuple_back (is : s.prod = "let_stmt") (form : formOf s = some ("let_stmt", "tuple")) :
    bindsAfter s = bindsAfter s0 := by
  have is0 : s0.stmt.prod = "let_stmt" := b.prod.symm.trans is
  have form0 : formOf s0.stmt = some ("let_stmt", "tuple") := (form_back b is).symm.trans form
  have self : s.stmt = s := stmt_same (by rw [is]; decide)
  have shape : ∀ t : Tree, t.stmt.prod = "let_stmt" → formOf t.stmt = some ("let_stmt", "tuple") →
      bindsAfter t = ((t.stmt.kids.drop 2).takeWhile fun k => !k.isLeafOf ")").filterMap fun k =>
        match k with
        | .leaf t => if t.shape == .lower then some t.text else none
        | .node _ _ => none := fun t i g => by
    unfold bindsAfter
    dsimp only
    rw [i, g] <;> rfl
  rw [shape s (by rw [self]; exact is) (by rw [self]; exact form), shape s0 is0 form0, self, b.kids, ← List.map_drop]
  exact (names_back b.atoms (s.kids.drop 2)).symm

omit reads laws hf map here hs w in
theorem tuple_binds (is : s.prod = "let_stmt") (list : (formOf s).any (·.2 == "tuple") = true) :
    bindsAfter s = bindsAfter s0 := by
  refine tuple_back b is ?_
  cases form : formOf s with
  | none =>
    rw [form] at list
    cases list
  | some o =>
    rw [form] at list
    rw [let_form is form, eq_of_beq (show (o.2 == "tuple") = true from list)]

theorem back_listed (is : s.prod = "let_stmt") (list : (formOf s).any (·.2 == "tuple") = true) {c : Tree}
    {rs : List String} (found : s.kids.find? (·.prod == "call") = some c)
    (called : listResults prm sp src f.name (.node "expr" [c]) = some rs)
    {r x : String} (mem : (r, x) ∈ rs.zip (bindsAfter s)) :
    ∃ ty u, Evals prm sp src f.name P rd (nameTy sp f pos m rootTy) (.node "expr" [c]) ty ∧ pathTy σ ty [.field r] = some u ∧
      Bound prm sp src f (binderName x pos) u := by
  have is0 : s0.stmt.prod = "let_stmt" := b.prod.symm.trans is
  have R := root_of (stmt_derived reads hf hs)
  have found0 := b.find found
  have isCall := found_prod found0
  have mem0 := List.mem_of_find?_eq_some found0
  have alone : ∀ {n : String}, letParts.contains n = true → n ≠ "call" →
      s0.stmt.kids.find? (·.prod == n) = none := fun hn ne =>
    let_alone R.derived.self is0 mem0 (by rw [isCall]; decide) hn (by rw [isCall]; exact ne)
  obtain ⟨ck, rfl⟩ := node_of (found_prod found) (by decide)
  have shape : m.written (.node "call" ck) = .node "call" (ck.map m.written) := written_node (by decide) (by decide)
  have called0 : listResults prm sp src f.name (atomExpr (m.written (.node "call" ck))) = some rs := by
    rw [shape]
    exact (results_written b.atoms ck).trans called
  have binds := tuple_binds b is list
  rw [binds] at mem
  obtain ⟨u, typed, root⟩ := map.binding here hs (b := binderName x pos)
    (ty := fieldTyOf (sp.exprTy f pos (atomExpr (m.written (.node "call" ck)))) r) (by
      unfold introduced
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
      have none1 : propagated? s0.stmt = none := by
        unfold propagated?
        rw [alone (n := "propagate_let_rhs") (by decide) (by decide)] <;> rfl
      simp only [is0, none1, alone (n := "ordinary_let_rhs") (by decide) (by decide), found0, called0]
      exact List.mem_map.2 ⟨(r, x), mem, rfl⟩)
  obtain ⟨ty, reads', path⟩ := Option.bind_eq_some_iff.1 typed
  have back : m.written (.node "expr" [.node "call" ck]) = atomExpr (m.written (.node "call" ck)) := written_expr _
  have own := (Own.self (t := s0.stmt) (by rw [is0]; decide)).kid R mem0 (by rw [isCall]; decide)
  have there : (pos, m.written (.node "expr" [.node "call" ck])) ∈ typedExprs f := by
    rw [back]
    refine Listed.typed_at here hs ?_
    rw [Listed.no_guard (by rw [is0]; decide) (no_when R.derived (by rw [is0]; decide))]
    exact Listed.trees_atom own (.inr isCall)
  refine ⟨ty, u, evals reads laws hf map w there (by rw [back]; exact reads'), path, ?_, root⟩
  exact introduced_root (e := (x, binderName x pos)) here hs (.inl ⟨(List.of_mem_zip mem).2, rfl⟩)

/-! ## A `match` -/

omit reads laws hf map here hs w in
theorem value_back (is : s.prod = "let_stmt") : valueForm? s0.stmt = (valueForm? s).map m.written := by
  have all : ∀ ks : List Tree, (ks.map m.written).find? (fun k => k.prod == "value_if" || k.prod == "value_match") =
      (ks.find? fun k => k.prod == "value_if" || k.prod == "value_match").map m.written := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      rw [List.map_cons, List.find?_cons, List.find?_cons, written_prod b.atoms, ih]
      cases k.prod == "value_if" || k.prod == "value_match" <;> rfl
  unfold valueForm?
  rw [is, b.prod.symm.trans is, b.kids]
  exact all s.kids

omit reads laws hf map here hs w in
/-- The tree whose arms a `match` has is the source's, and the row evaluates
its scrutinee alone. -/
theorem matched_back (R : Root s0.stmt) (kind : (matched s).prod = "match_stmt" ∨ (matched s).prod = "value_match") :
    s.prod ≠ "stmt" ∧ s0.stmt.prod ∉ guardNames ∧ s0.stmt.prod ≠ "" ∧ s0.stmt.prod ≠ "stmt" ∧
      (matched s0.stmt).prod = (matched s).prod ∧ (matched s0.stmt).kids = (matched s).kids.map m.written ∧
      (∀ c, (matched s0.stmt).kids.find? (·.prod == "expr") = some c → Own s0.stmt c ∧
        ∀ e ∈ rowExprs s0.stmt, e = c) := by
  cases v : valueForm? s with
  | some t =>
    obtain ⟨is, _, _⟩ := value_right v
    have is0 : s0.stmt.prod = "let_stmt" := b.prod.symm.trans is
    have v0 : valueForm? s0.stmt = some (m.written t) := by
      rw [value_back b is, v] <;> rfl
    obtain ⟨_, mem, right⟩ := value_right v0
    have e : matched s = t := by
      unfold matched
      rw [v] <;> rfl
    have e0 : matched s0.stmt = m.written t := by
      unfold matched
      rw [v0] <;> rfl
    have prod : (m.written t).prod = t.prod := written_prod b.atoms t
    have isMatch : t.prod = "value_match" := by
      rw [e] at kind
      rcases kind with h | h
      · rw [prod, h] at right
        exact absurd right (by decide)
      · exact h
    rw [e, e0, is0, is]
    refine ⟨by decide, by decide, by decide, by decide, prod,
      kids_back (by rw [isMatch]; decide) (by rw [isMatch]; decide), fun c hc => ?_⟩
    refine ⟨(right_own R is0 mem right).kid R (List.mem_of_find?_eq_some hc) (by rw [found_prod hc]; decide),
      fun e he => ?_⟩
    obtain ⟨k, x, o, shape, _⟩ := let_right R.derived.self is0 mem right
    have one : c ∈ rowExprs s0.stmt := by
      have isMatch0 : (m.written t).prod = "value_match" := prod.trans isMatch
      obtain ⟨tl, whole⟩ := node_of isMatch0 (by decide)
      rw [whole] at hc
      have hc : tl.find? (·.prod == "expr") = some c := hc
      have found : rowExprs (.node "let_stmt" [.leaf k, .leaf x, .leaf o, .node "value_match" tl]) =
          (tl.find? (·.prod == "expr")).toList := by
        have node : ∀ q l, (Tree.node q l).prod = q := fun _ _ => rfl
        have leaf : ∀ t, (Tree.leaf t).prod = "" := fun _ => rfl
        have inside : ∀ q l, (Tree.node q l).kids = l := fun _ _ => rfl
        cases here : tl.find? (·.prod == "expr") with
        | none => simp [rowExprs, letRights, node, leaf, inside, here]
        | some _ => simp [rowExprs, letRights, node, leaf, inside, here]
      rw [shape, whole, found, hc]
      exact List.mem_singleton.2 rfl
    exact let_one is0 he one
  | none =>
    have e : matched s = s := by
      unfold matched
      rw [v] <;> rfl
    rw [e] at kind ⊢
    have other : s.prod ≠ "let_stmt" := by rcases kind with h | h <;> rw [h] <;> decide
    have e0 : matched s0.stmt = s0.stmt := by
      unfold matched valueForm?
      rw [ite_eq_right (by rw [← b.prod]; simpa using other)] <;> rfl
    rw [e0, ← b.prod]
    refine ⟨by rcases kind with h | h <;> rw [h] <;> decide, by rcases kind with h | h <;> rw [h] <;> decide,
      by rcases kind with h | h <;> rw [h] <;> decide, by rcases kind with h | h <;> rw [h] <;> decide, rfl, b.kids,
      fun c hc => ?_⟩
    refine ⟨(Own.self (t := s0.stmt) (by rw [← b.prod]; rcases kind with h | h <;> rw [h] <;> decide)).kid R
      (List.mem_of_find?_eq_some hc) (by rw [found_prod hc]; decide), fun e he => ?_⟩
    unfold rowExprs at he
    rw [← b.prod] at he
    rcases kind with h | h
    · rw [h] at he
      have he : e ∈ (s0.stmt.kids.find? (·.prod == "expr")).toList := he
      rw [hc] at he
      exact List.mem_singleton.1 he
    · rw [h] at he
      have he : e ∈ ([] : List Tree) := he
      cases he

omit reads laws hf map here hs w in
theorem arm_back (plain : s.prod ≠ "stmt") (kids : (matched s0.stmt).kids = (matched s).kids.map m.written)
    {k : Nat} {arm : Tree} (ha : (armsOf s)[k]? = some arm) {p : String × String} (hp : p ∈ armBinders arm) :
    (armsOf s0)[k]? = some (m.written arm) ∧ p ∈ armBinders (m.written arm) ∧ arm.prod = "arm" := by
  have arms : armsOf s0 = (armsOf s).map m.written := by
    have e1 : armsOf s = (matched s).kids.filter (·.prod == "arm") := by
      unfold armsOf matched
      dsimp only
      rw [stmt_same plain]
    have e0 : armsOf s0 = (matched s0.stmt).kids.filter (·.prod == "arm") := rfl
    rw [e0, e1, kids, filter_back b.atoms]
  have ha0 : (armsOf s0)[k]? = some (m.written arm) := by
    rw [arms, List.getElem?_map, ha] <;> rfl
  have isArm : arm.prod = "arm" := by
    have mem := List.mem_of_getElem? ha
    unfold armsOf at mem
    exact eq_of_beq (List.mem_filter.1 mem).2
  have hp0 := binders_back b.atoms isArm hp
  exact ⟨ha0, hp0, isArm⟩

theorem back_arms (kind : (testKind? s).getD s.prod = "match_stmt") {c : Tree}
    (expr : (matched s).kids.find? (·.prod == "expr") = some c) {k : Nat} {arm : Tree} (ha : (armsOf s)[k]? = some arm)
    {p : String × String} (hp : p ∈ armBinders arm) :
    ∃ ty u, Evals prm sp src f.name P rd (nameTy sp f pos m rootTy) (dispatchedExpr c) ty ∧
      pathTy σ ty [.payload (((firstLeaf? arm.kids).map (·.text)).getD "") p.1] = some u ∧
      if (scrutineeThrough? c).isSome then
        ∃ r, sp.refOf u = some r ∧ Bound prm sp src f (binderName p.2 (pos ++ [k])) r
      else Bound prm sp src f (binderName p.2 (pos ++ [k])) u := by
  have kind := matched_kind kind
  have R := root_of (stmt_derived reads hf hs)
  obtain ⟨plain, other, node, plain0, prod, kids, only⟩ := matched_back b R kind
  have expr0 : (matched s0.stmt).kids.find? (·.prod == "expr") = some (m.written c) := by
    rw [kids, find_back b.atoms, expr] <;> rfl
  obtain ⟨own, only⟩ := only _ expr0
  obtain ⟨ha0, hp0, isArm⟩ := arm_back b plain kids ha hp
  have first : firstLeaf? (m.written arm).kids = firstLeaf? arm.kids := by
    rw [kids_back (by rw [isArm]; decide) (by rw [isArm]; decide), first_back b.atoms]
  have isExpr := found_prod expr
  obtain ⟨back, through⟩ := dispatched_back b.atoms isExpr (b.plain.imp id fun ⟨e, he, moves⟩ => by
    rw [only e he] at moves
    exact moves)
  have there : (pos, m.written (dispatchedExpr c)) ∈ typedExprs f := by
    rw [back]
    refine Listed.typed_at here hs ?_
    rw [Listed.no_guard node (no_when R.derived other)]
    exact dispatched_typed R own (found_prod expr0)
  obtain ⟨v, typed, root⟩ := map.binding here hs (b := binderName p.2 (pos ++ [k]))
    (ty := if (scrutineeThrough? (m.written c)).isSome then
      ((sp.exprTy f pos (dispatchedExpr (m.written c))).bind fun t =>
        pathTy σ t [.payload (((firstLeaf? (m.written arm).kids).map (·.text)).getD "") p.1]).bind sp.refOf
      else (sp.exprTy f pos (dispatchedExpr (m.written c))).bind fun t =>
        pathTy σ t [.payload (((firstLeaf? (m.written arm).kids).map (·.text)).getD "") p.1]) (by
      unfold introduced
      refine List.mem_append_right _ ?_
      dsimp only
      have expr0 : ((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr") = some (m.written c) := expr0
      rw [expr0]
      exact List.mem_flatMap.2 ⟨(m.written arm, k), List.mem_zipIdx_iff_getElem?.2 ha0, List.mem_map.2 ⟨p, hp0, rfl⟩⟩)
  have bound := arm_bound here hs (by rw [prod]; exact kind) ha0 hp0
  rw [← through, first] at typed
  cases ref : (scrutineeThrough? c).isSome with
  | true =>
    rw [ref, ite_eq_left rfl] at typed
    obtain ⟨u, typed, refers⟩ := Option.bind_eq_some_iff.1 typed
    obtain ⟨ty, reads', path⟩ := Option.bind_eq_some_iff.1 typed
    refine ⟨ty, u, evals reads laws hf map w there (by rw [back]; exact reads'), path, ?_⟩
    rw [ite_eq_left rfl]
    exact ⟨v, refers, bound, root⟩
  | false =>
    rw [ref, ite_eq_right (by decide)] at typed
    obtain ⟨ty, reads', path⟩ := Option.bind_eq_some_iff.1 typed
    refine ⟨ty, v, evals reads laws hf map w there (by rw [back]; exact reads'), path, ?_⟩
    rw [ite_eq_right (by decide)]
    exact ⟨bound, root⟩

omit laws map here w in
/-- What a scrutinee names through a reference is a place. -/
theorem back_dispatch (kind : (testKind? s).getD s.prod = "match_stmt") {c p : Tree}
    (expr : (matched s).kids.find? (·.prod == "expr") = some c) (through : scrutineeThrough? c = some p) :
    p.prod = "place" ∧ Own s0.stmt (m.written p) := by
  have R := root_of (stmt_derived reads hf hs)
  obtain ⟨_, _, _, _, _, kids, only⟩ := matched_back b R (matched_kind kind)
  have expr0 : (matched s0.stmt).kids.find? (·.prod == "expr") = some (m.written c) := by
    rw [kids, find_back b.atoms, expr] <;> rfl
  obtain ⟨own, only⟩ := only _ expr0
  obtain ⟨back, both⟩ := dispatched_back b.atoms (found_prod expr) (b.plain.imp id fun ⟨e, he, moves⟩ => by
    rw [only e he] at moves
    exact moves)
  cases there : scrutineeThrough? (m.written c) with
  | none =>
    rw [through, there] at both
    cases both
  | some p' =>
    have place := (through_place R own there).2
    unfold dispatchedExpr at back
    rw [through, there] at back
    dsimp only at back
    rw [written_one (p := "expr") _ (by decide) (by decide), written_single] at back
    have e := (List.cons.inj (Tree.node.inj (List.cons.inj (Tree.node.inj back).2).1).2).1
    refine ⟨?_, by rw [e]; exact (through_place R own there).1⟩
    rw [← written_prod b.atoms p, e]
    exact place

/-! ## A counted loop and an atomic statement -/

omit reads laws hf map here hs w in
/-- A statement that evaluates no expression moves no part. -/
theorem same_back (is : s.prod = "for_stmt" ∨ s.prod = "atomic_stmt") : (∀ t, m.written t = t) ∧ s0.stmt = s := by
  have same : ∀ t, m.written t = t := by
    rcases b.plain with same | ⟨e, he, _⟩
    · exact same
    · unfold rowExprs at he
      rw [← b.prod] at he
      rcases is with h | h <;>
      · rw [h] at he
        have he : e ∈ ([] : List Tree) := he
        cases he
  refine ⟨same, ?_⟩
  have back : ∀ {n : String}, n ≠ "" → s.prod = n → s0.stmt = s := fun some_ is => by
    obtain ⟨l0, e0⟩ := node_of (b.prod.symm.trans is) some_
    obtain ⟨l, rfl⟩ := node_of is some_
    have kids := b.kids
    rw [e0] at kids ⊢
    have kids : l0 = l.map m.written := kids
    rw [kids, map_same fun k _ => same k]
  exact is.elim (back (by decide)) (back (by decide))

theorem back_counted (is : s.prod = "for_stmt") {fb lo hi : Tree} {x : String}
    (found : s.kids.find? (·.prod == "for_binding") = some fb) (two : fb.kids.filter (·.prod == "atom") = [lo, hi])
    (one : bindsIn s 0 = [x]) :
    ∃ t u, (P → AtomTyped rd (nameTy sp f pos m rootTy) lo ∧ AtomTyped rd (nameTy sp f pos m rootTy) hi) ∧
      rd.exprTy (atomExpr lo) = some t ∧ rd.exprTy (atomExpr hi) = some u ∧
      Bound prm sp src f (hiddenName "lower" pos) t ∧ Bound prm sp src f (hiddenName "upper" pos) u ∧
      Bound prm sp src f (binderName x (pos ++ [0])) t := by
  obtain ⟨same, eq⟩ := same_back b (.inl is)
  have R := root_of (stmt_derived reads hf hs)
  have found0 : s0.stmt.kids.find? (·.prod == "for_binding") = some fb := by rw [eq]; exact found
  have is0 : s0.stmt.prod = "for_stmt" := by rw [eq]; exact is
  have one0 : bindsIn s0 0 = [x] := by
    rw [← one, ← eq]
    unfold bindsIn
    dsimp only
    rw [stmt_same (s := s0.stmt) (by rw [is0]; decide)]
  have isBinding := found_prod found0
  have ownB : Own s0.stmt fb := by
    refine own_child R.small (Own.self (t := s0.stmt) (by rw [is0]; decide)) (List.mem_of_find?_eq_some found0)
      (by rw [isBinding]; decide) ?_
    unfold Listed.nestedIn
    rw [isBinding, is0] <;> rfl
  have whole : beforeGuard s0 = s0.stmt :=
    Listed.no_guard (by rw [is0]; decide) (no_when R.derived (by rw [is0]; decide))
  have each : ∀ a ∈ [lo, hi], (pos, atomExpr a) ∈ typedExprs f ∧ ∃ ak, a = .node "atom" ak := fun a ha => by
    rw [← two] at ha
    obtain ⟨mem, atom⟩ := List.mem_filter.1 ha
    have atom := eq_of_beq atom
    refine ⟨Listed.typed_at here hs ?_, node_of atom (by decide)⟩
    rw [whole]
    exact Listed.trees_atom (ownB.kid R mem (by rw [atom]; decide)) (.inl atom)
  have typed : P → ∀ a ∈ [lo, hi], AtomTyped rd (nameTy sp f pos m rootTy) a := fun p a ha => by
    obtain ⟨mem, ak, rfl⟩ := each a ha
    exact atom_typed reads laws hf map (w.walks p).types (by rw [same]; exact mem)
  have ask : ∀ {r : String} {ty : Option σ.Ty}, (r, ty) ∈
      (bindsIn s0 0).map (fun x => (binderName x (pos ++ [0]), operandTy sp f pos lo)) ++
        [(hiddenName "lower" pos, operandTy sp f pos lo), (hiddenName "upper" pos, operandTy sp f pos hi)] →
      ∃ t, ty = some t ∧ Fixed prm sp src f r t := fun mem => map.binding here hs (by
    unfold introduced
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    rw [is0, found0]
    show _ ∈ (match some (fb.kids.filter (·.prod == "atom")) with
      | some [lo, hi] => (bindsIn s0 0).map (fun x => (binderName x (pos ++ [0]), operandTy sp f pos lo)) ++
          [(hiddenName "lower" pos, operandTy sp f pos lo), (hiddenName "upper" pos, operandTy sp f pos hi)]
      | _ => [])
    rw [two]
    exact mem)
  obtain ⟨t, h1, root1⟩ := ask (r := hiddenName "lower" pos) (ty := operandTy sp f pos lo)
    (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨u, h2, root2⟩ := ask (r := hiddenName "upper" pos) (ty := operandTy sp f pos hi)
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨t', h3, root3⟩ := ask (r := binderName x (pos ++ [0])) (ty := operandTy sp f pos lo)
    (List.mem_append_left _ (by rw [one0]; exact List.mem_singleton.2 rfl))
  rw [h1] at h3
  cases h3
  have capture : ∀ r ∈ countedCaptures pos, r ∈ bindingRoots f := fun r hr => by
    unfold bindingRoots
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨pos, here, ?_⟩)
    rw [hs]
    dsimp only
    refine List.mem_append_right _ ?_
    rw [is0]
    exact hr
  have blocks : 0 < (blocksOf s0).length := by simp [blocksOf, valueForm?, formBlocks, is0]
  refine ⟨t, u, fun p => ⟨typed p lo (by simp), typed p hi (by simp)⟩, ?_, ?_, ⟨capture _ (by simp [countedCaptures]), root1⟩,
    ⟨capture _ (by simp [countedCaptures]), root2⟩, ?_, root3⟩
  · rw [w.exprs, same]
    exact h1
  · rw [w.exprs, same]
    exact h2
  · refine introduced_root (e := (x, binderName x (pos ++ [0]))) here hs (.inr ⟨0, blocks, ?_, rfl⟩)
    rw [one0]
    exact List.mem_singleton.2 rfl

omit laws hf in
theorem back_atomic (is : s.prod = "atomic_stmt") {x : String} {p : Tree} (one : (x, p) ∈ atomicTargets s) :
    ∃ hty sty rty, rd.exprTy (placeExpr p) = some hty ∧ sp.stateOf hty = some sty ∧ sp.refOf sty = some rty ∧
      Bound prm sp src f (binderName x (pos ++ [0])) rty ∧ σ.referent rty = some sty := by
  obtain ⟨same, eq⟩ := same_back b (.inr is)
  have is0 : s0.stmt.prod = "atomic_stmt" := by rw [eq]; exact is
  have own : atomicTargets s0.stmt = atomicTargets s0 := by
    unfold atomicTargets
    dsimp only
    rw [stmt_same (s := s0.stmt) (by rw [is0]; decide)]
  have one0 : (x, p) ∈ atomicTargets s0 := by
    rw [← own, eq]
    exact one
  obtain ⟨rty, typed, root⟩ := map.binding here hs (b := binderName x (pos ++ [0]))
    (ty := ((sp.exprTy f pos (placeExpr p)).bind sp.stateOf).bind sp.refOf) (by
      unfold introduced
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      dsimp only
      rw [is0, ite_eq_right (by decide)]
      exact List.mem_map.2 ⟨(x, p), one0, rfl⟩)
  obtain ⟨sty, typed, refers⟩ := Option.bind_eq_some_iff.1 typed
  obtain ⟨hty, typed, states⟩ := Option.bind_eq_some_iff.1 typed
  have blocks : 0 < (blocksOf s0).length := by simp [blocksOf, valueForm?, formBlocks, is0]
  have binds : x ∈ bindsIn s0 0 := by
    unfold bindsIn
    dsimp only
    rw [is0, own, ite_eq_right (by decide), ite_eq_left (by decide)]
    exact List.mem_map.2 ⟨(x, p), one0, rfl⟩
  refine ⟨hty, sty, rty, ?_, states, refers, ⟨?_, root⟩, reads.references sty rty refers⟩
  · rw [w.exprs, same]
    exact typed
  · exact introduced_root (e := (x, binderName x (pos ++ [0]))) here hs (.inr ⟨0, blocks, binds, rfl⟩)

/-! ## The two kinds of rows -/

/-- What the source says of a statement that destructures no place. -/
theorem types_apart (apart : s0.stmt.prod = "let_stmt" → ∀ k ∈ s0.stmt.kids, k.prod ≠ "place") :
    RowTypes prm sp src f pos P rd (nameTy sp f pos m rootTy) s where
  lets is _ _ _ _ _ hk right expr := back_lets reads laws hf map here hs b w is hk right expr
  outcome is _ h := back_outcome reads laws hf map here hs b w is h
  listed is list _ _ found called _ _ mem := back_listed reads laws hf map here hs b w is list found called mem
  parts is p found := by
    have found0 := b.find found
    exact absurd (found_prod found0) (apart (b.prod.symm.trans is) _ (List.mem_of_find?_eq_some found0))
  gives is _ _ _ init expr := back_gives reads laws hf map here hs b w is init expr
  arms kind _ expr _ _ ha _ hp := back_arms reads laws hf map here hs b w kind expr ha hp
  dispatch kind _ expr _ through := (back_dispatch reads hf hs b kind expr through).1
  counted is _ _ _ _ found two one := back_counted reads laws hf map here hs b w is found two one
  atomic is _ _ one := back_atomic reads map here hs b w is one
  unsaved kind _ expr := b.unsaved ((stmt_derived reads hf hs).imp fun _ h => h.fit) kind expr

omit reads laws hf map here hs b w in
/-- A replacement of the place in a destructuring keeps its field
bindings and introduces no other kind of initializer. -/
theorem replaced_place {p p' : Tree} (R : Root s0.stmt) (is0 : s0.stmt.prod = "let_stmt")
    (mem : p ∈ s0.stmt.kids) (place : p.prod = "place")
    (kids : s.kids = s0.stmt.kids.map fun k => if k.prod == "place" then p' else k) (place' : p'.prod = "place") :
    (∀ {n : String}, letParts.contains n = true → n ≠ "place" → s.kids.find? (·.prod == n) = none) ∧
    valueForm? s = none ∧ (∀ p1, s.kids.find? (·.prod == "place") = some p1 → p1 = p') ∧
    ∀ fb ∈ (s.kids.filter (·.prod == "fieldbind_list")).flatMap Tree.kids,
      fb ∈ (s0.stmt.kids.filter (·.prod == "fieldbind_list")).flatMap Tree.kids := by
  have alone : ∀ {n : String}, letParts.contains n = true → n ≠ "place" →
      s0.stmt.kids.find? (·.prod == n) = none := fun hn ne =>
    let_alone R.derived.self is0 mem (by rw [place]; decide) hn (by rw [place]; exact ne)
  have from0 : ∀ k ∈ s.kids, k = p' ∨ k ∈ s0.stmt.kids ∧ k.prod ≠ "place" := fun k hk => by
    rw [kids] at hk
    obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hk
    split
    · exact .inl rfl
    · next no => exact .inr ⟨hk0, fun e => no (beq_iff_eq.2 e)⟩
  have gone : ∀ {n : String}, letParts.contains n = true → n ≠ "place" → ∀ k ∈ s.kids, k.prod ≠ n :=
    fun hn ne k hk e => by
      rcases from0 k hk with rfl | ⟨hk0, _⟩
      · exact ne (e.symm.trans place')
      · exact absurd (beq_iff_eq.2 e) (List.find?_eq_none.1 (alone hn ne) k hk0)
  have none_ : ∀ {n : String}, letParts.contains n = true → n ≠ "place" → s.kids.find? (·.prod == n) = none :=
    fun hn ne => List.find?_eq_none.2 fun k hk e => gone hn ne k hk (eq_of_beq e)
  refine ⟨none_, ?_, ?_, ?_⟩
  · cases v : valueForm? s with
    | none => rfl
    | some t =>
      obtain ⟨_, ht, right⟩ := value_right v
      have ne : t.prod ≠ "place" := fun e => by
        rw [e] at right
        exact absurd right (by decide)
      exact absurd rfl (gone (right_part _ right) ne t ht)
  · intro p1 found
    rcases from0 p1 (List.mem_of_find?_eq_some found) with e | ⟨_, no⟩
    · exact e
    · exact absurd (found_prod found) no
  · intro fb hb
    obtain ⟨fl, hl, hfb⟩ := List.mem_flatMap.1 hb
    obtain ⟨hl, isList⟩ := List.mem_filter.1 hl
    refine List.mem_flatMap.2 ⟨fl, List.mem_filter.2 ⟨?_, isList⟩, hfb⟩
    rcases from0 fl hl with rfl | ⟨h, _⟩
    · rw [place'] at isList
      exact absurd isList (by decide)
    · exact h

omit laws b w in
/-- Each binder of a statement that destructures the place `p` takes the field
it names, and the source gives it that field's type. -/
theorem part_typed {p fb y : Tree} {fld bt : Tok} (is0 : s0.stmt.prod = "let_stmt") (mem : p ∈ s0.stmt.kids)
    (place : p.prod = "place") (hb0 : fb ∈ (s0.stmt.kids.filter (·.prod == "fieldbind_list")).flatMap Tree.kids)
    (hk : fb.kids = [.leaf fld, y, .leaf bt]) :
    ∃ t u, sp.exprTy f pos (placeExpr p) = some t ∧ pathTy σ t [.field fld.text] = some u ∧
      Bound prm sp src f (binderName bt.text pos) u := by
  have R := root_of (stmt_derived reads hf hs)
  have alone : ∀ {n : String}, letParts.contains n = true → n ≠ "place" →
      s0.stmt.kids.find? (·.prod == n) = none := fun hn ne =>
    let_alone R.derived.self is0 mem (by rw [place]; decide) hn (by rw [place]; exact ne)
  have found0 := place_found R is0 mem place
  obtain ⟨u, asked, root⟩ := map.binding here hs (b := binderName bt.text pos)
    (ty := fieldTyOf (sp.exprTy f pos (placeExpr p)) fld.text) (by
      unfold introduced
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
      have none1 : propagated? s0.stmt = none := by
        unfold propagated?
        rw [alone (n := "propagate_let_rhs") (by decide) (by decide)] <;> rfl
      simp only [is0, none1, alone (n := "ordinary_let_rhs") (by decide) (by decide),
        alone (n := "call") (by decide) (by decide), found0]
      refine List.mem_filterMap.2 ⟨fb, hb0, ?_⟩
      rw [hk] <;> rfl)
  obtain ⟨t, reads', path⟩ := Option.bind_eq_some_iff.1 asked
  exact ⟨t, u, reads', path,
    introduced_root (e := (bt.text, binderName bt.text pos)) here hs (.inl ⟨part_after R is0 mem place hb0 hk, rfl⟩),
    root⟩

omit laws b w in
/-- What the source says of a statement that destructures the place `p`, where
the row's tree has the place `p'` in its stead. -/
theorem types_place {B : String → Option σ.Ty} {p p' : Tree} (is0 : s0.stmt.prod = "let_stmt") (mem : p ∈ s0.stmt.kids)
    (place : p.prod = "place") (is : s.prod = "let_stmt")
    (kids : s.kids = s0.stmt.kids.map fun k => if k.prod == "place" then p' else k) (place' : p'.prod = "place")
    (typed : ∀ t u fld, sp.exprTy f pos (placeExpr p) = some t → pathTy σ t [.field fld] = some u → P →
      PlaceTyped rd B p' (some t)) : RowTypes prm sp src f pos P rd B s := by
  have R := root_of (stmt_derived reads hf hs)
  obtain ⟨none_, v, one, fields⟩ := replaced_place R is0 mem place kids place'
  have other : (testKind? s).getD s.prod ≠ "match_stmt" := fun kind => by
    have kind := matched_kind kind
    unfold matched at kind
    rw [v] at kind
    have kind : s.prod = "match_stmt" ∨ s.prod = "value_match" := kind
    rw [is] at kind
    exact absurd kind (by decide)
  refine ⟨fun _ _ _ _ rhs _ _ right => ?_, fun _ e h => ?_, fun _ _ c _ found => ?_, fun _ p1 found fb hb fld y bt hk => ?_,
    fun e => ?_, fun kind => absurd kind other, fun kind => absurd kind other, fun e => ?_, fun e => ?_,
    fun kind => absurd kind other⟩
  · rw [none_ (n := "ordinary_let_rhs") (by decide) (by decide)] at right
    cases right
  · unfold propagated? at h
    rw [none_ (n := "propagate_let_rhs") (by decide) (by decide)] at h
    cases h
  · rw [none_ (n := "call") (by decide) (by decide)] at found
    cases found
  · have is1 := one p1 found
    subst is1
    have hb0 := fields fb hb
    obtain ⟨t, u, reads', path, root⟩ := part_typed reads hf map here hs is0 mem place hb0 hk
    exact ⟨t, u, typed t u _ reads' path, path, root⟩
  · rw [is] at e
    exact absurd e (by decide)
  · rw [is] at e
    exact absurd e (by decide)
  · rw [is] at e
    exact absurd e (by decide)

omit reads laws hf map here hs b w in
/-- A `let` has one place at most. -/
theorem place_one {t p k : Tree} (d : Derived t) (is : t.prod = "let_stmt") (mem : p ∈ t.kids) (place : p.prod = "place")
    (hk : k ∈ t.kids) (kind : k.prod = "place") : k = p := by
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  exact one_kid (S := letParts) (by decide) let_parts d hk mem (by rw [kind]; decide) (by rw [place]; decide)

omit b in
/-- The place a destructuring takes apart is typed as the source types it,
wherever a row has a tree that is written back to it. -/
theorem place_back {p p' : Tree} (is0 : s0.stmt.prod = "let_stmt") (mem : p ∈ s0.stmt.kids) (place : p.prod = "place")
    (same : m.written p' = p) (t u : σ.Ty) (fld : String) (ht : sp.exprTy f pos (placeExpr p) = some t)
    (hu : pathTy σ t [.field fld] = some u) (now : P) : PlaceTyped rd (nameTy sp f pos m rootTy) p' (some t) := by
  have R := root_of (stmt_derived reads hf hs)
  have own := (Own.self (t := s0.stmt) (by rw [is0]; decide)).kid R mem (by rw [place]; decide)
  have there : (pos, placeExpr p) ∈ typedExprs f := by
    refine Listed.typed_at here hs ?_
    rw [Listed.no_guard (by rw [is0]; decide) (no_when R.derived (by rw [is0]; decide))]
    exact Listed.trees_place own place
  obtain ⟨ks, rfl⟩ := node_of place (by decide)
  have fixed := fixed_place (prm := prm) (sp := sp) (src := src) (f := f) (rootTy := rootTy) (pageTy := pageTy) pos "place" ks
  have plain : ¬(measured? prm src (.node "place" ks)).isSome = true := fun measure => by
    rw [ite_eq_left measure] at fixed
    obtain ⟨t', e, h⟩ := map.expr there fixed
    cases e
    rw [ht] at h
    cases h
    unfold pathTy at hu
    rw [laws.int_no_field] at hu
    cases hu
  rw [ite_eq_right plain] at fixed
  rw [← ht]
  exact place_typed reads laws hf map (w.walks now).types there (fun _ _ _ => by rw [same]; exact there) fun _ _ _ single => by
    rw [same] at single ⊢
    exact fixed.trans (sourcePlaceTy_plain single)

omit b in
/-- What the source says of a statement a row carries out as it stands. -/
theorem types_plain (none_ : m.held = []) : RowTypes prm sp src f pos P rd (nameTy sp f pos m rootTy) s0.stmt := by
  have same := written_none none_
  by_cases apart : s0.stmt.prod = "let_stmt" ∧ ∃ p ∈ s0.stmt.kids, p.prod = "place"
  · obtain ⟨is0, p, mem, place⟩ := apart
    have R := root_of (stmt_derived reads hf hs)
    refine types_place reads hf map here hs is0 mem place is0 (map_same fun k hk => ?_).symm place
      (place_back reads laws hf map here hs w is0 mem place (same p))
    split
    · next kind => exact (place_one R.derived.self is0 mem place hk (eq_of_beq kind)).symm
    · rfl
  · refine types_apart reads laws hf map here hs ⟨w.atoms, rfl, (map_same fun k _ => same k).symm, .inl same, .inl same⟩ w
      fun is k hk place => apart ⟨is, k, hk, place⟩

omit reads laws hf map here hs b w in
theorem place_operand {p e : Tree} (R : Root s0.stmt)
    (is0 : s0.stmt.prod = "let_stmt") (mem : p ∈ s0.stmt.kids) (place : p.prod = "place")
    (he : e ∈ rowExprs s0.stmt) : e = .node "expr" [.node "atom" [wordLeaf "move", p]] := by
  have none_ : ∀ {n : String}, letParts.contains n = true → n ≠ "place" → ∀ k ∈ s0.stmt.kids, k.prod ≠ n :=
    fun hn ne k hk e => absurd (beq_iff_eq.2 e) (List.find?_eq_none.1
      (let_alone R.derived.self is0 mem (by rw [place]; decide) hn (by rw [place]; exact ne)) k hk)
  unfold rowExprs at he
  rw [is0] at he
  obtain ⟨k, hk, h⟩ := List.exists_of_findSome?_eq_some (Option.mem_toList.1 he)
  split at h
  · next call => exact absurd (eq_of_beq call) (none_ (by decide) (by decide) k hk)
  · split at h
    · next right =>
      have right : k.prod ∈ letRights := List.contains_iff_mem.1 right
      exact absurd rfl (none_ (right_part _ right) (fun e => by rw [e] at right; exact absurd right (by decide)) k hk)
    · split at h
      · next kind =>
        cases h
        rw [place_one R.derived.self is0 mem place hk (eq_of_beq (Bool.and_eq_true_iff.1 kind).1)]
      · cases h

/-- What the row reads in place of a destructured value. -/
def PlaceOrigin (m : PartMove) (p v : Tree) : Prop :=
  m.written v = p ∨ ∃ y : Tok, v = .node "place" [.node "pbase" [.leaf y]] ∧
    m.held.lookup y.text = some (.node "atom" [wordLeaf "move", p]) ∧
    (movedPart? (.node "atom" [wordLeaf "move", p])).isSome = true

omit reads laws hf map here hs b w in
/-- The place a destructuring reads on its second row is written back
to the original place, or names a held value of that move. -/
theorem second_place {scope : List (String × String)} {p : Tree} (R : Root s0.stmt)
    (atoms : HeldAtoms m.held) (moves : partMove? scope s0.stmt = some m)
    (is0 : s0.stmt.prod = "let_stmt") (mem : p ∈ s0.stmt.kids) (place : p.prod = "place") :
    m.stmt.prod = "let_stmt" ∧ ∃ v, m.stmt.kids = (s0.stmt.kids.map fun k => if k.prod == "place" then v else k) ∧
      v.prod = "place" ∧ PlaceOrigin m p v := by
  have all : ∀ e ∈ rowExprs s0.stmt, Written e := fun e he => row_written R he
  obtain ⟨e, he, a, ha, moved⟩ := partMove_moves moves
  have one := place_operand R is0 mem place he
  subst one
  have ha : a ∈ [Tree.node "atom" [wordLeaf "move", p]] := ha
  rw [List.mem_singleton.1 ha] at moved
  obtain ⟨numbered, es', stmt, back, prods, unsaved⟩ := partMove_restored moves all
  have single : rowExprs s0.stmt = [.node "expr" [.node "atom" [wordLeaf "move", p]]] := by
    have shape : ∃ o : Option Tree, rowExprs s0.stmt = o.toList := by
      unfold rowExprs
      rw [is0]
      exact ⟨_, rfl⟩
    obtain ⟨o, shape⟩ := shape
    rw [shape] at he ⊢
    rw [Option.mem_toList.1 he] <;> rfl
  rw [single] at back
  obtain ⟨e1, l1, rfl, back1, rest⟩ := List.map_eq_cons_iff.1 back
  cases List.map_eq_nil_iff.1 rest
  obtain ⟨l', rfl, inner⟩ := expr_back (prods e1 List.mem_cons_self) back1
  obtain ⟨a', l2, rfl, atom, rest⟩ := List.map_eq_cons_iff.1 inner
  cases List.map_eq_nil_iff.1 rest
  obtain ⟨al, rfl⟩ := node_of (show a'.prod = "atom" by rw [← written_prod atoms a', atom]; rfl) (by decide)
  -- The row's place is the source's, or the name that holds its value.
  have key : ∃ w' v, al = [.leaf w', v] ∧ v.prod = "place" ∧ PlaceOrigin m p v := by
    cases whole : movedWhole? "atom" al with
    | some x =>
      obtain ⟨_, w', y, rfl, rfl⟩ := moved_own whole fun w p eq => by
        subst eq
        exact unsaved _ List.mem_cons_self w p rfl
      refine ⟨w', _, rfl, rfl, .inr ⟨y, rfl, ?_, moved⟩⟩
      cases held : m.held.lookup y.text with
      | none =>
        rw [written_unheld whole held] at atom
        cases atom
        exact absurd (show false = true from moved) (by decide)
      | some a =>
        rw [written_held whole held] at atom
        subst atom
        rfl
    | none =>
      rw [written_kept whole (by decide)] at atom
      injection atom with _ atom
      obtain ⟨w', l3, rfl, word, rest⟩ := List.map_eq_cons_iff.1 atom
      obtain ⟨v, l4, rfl, same, rest⟩ := List.map_eq_cons_iff.1 rest
      cases List.map_eq_nil_iff.1 rest
      obtain rfl := written_word atoms word
      exact ⟨_, v, rfl, by rw [← written_prod atoms v, same]; exact place,
        .inl same⟩
  obtain ⟨w', v, rfl, isPlace, origin⟩ := key
  have kids : m.stmt.kids = s0.stmt.kids.map fun k => if k.prod == "place" then v else k := by
    rw [stmt]
    unfold withRowExprs
    rw [is0]
    refine List.map_congr_left fun k hk => ?_
    have found : [Tree.leaf w', v].find? (·.prod == "place") = some v := by
      have word : ((Tree.leaf w').prod == "place") = false := (by decide : (("" : String) == "place") = false)
      rw [List.find?_cons, word, List.find?_cons, beq_iff_eq.2 isPlace]
    have none_ : ∀ {n : String}, letParts.contains n = true → n ≠ "place" → k.prod ≠ n := fun hn ne e =>
      absurd (beq_iff_eq.2 e) (List.find?_eq_none.1
        (let_alone R.derived.self is0 mem (by rw [place]; decide) hn (by rw [place]; exact ne)) k hk)
    have c1 : ¬(k.prod == "call") = true := fun e => none_ (n := "call") (by decide) (by decide) (eq_of_beq e)
    have c2 : ¬letRights.contains k.prod = true := fun e => by
      have right : k.prod ∈ letRights := List.contains_iff_mem.1 e
      exact none_ (right_part _ right) (fun e => by rw [e] at right; exact absurd right (by decide)) rfl
    rw [ite_eq_right c1, ite_eq_right c2]
    by_cases kind : (k.prod == "place") = true
    · rw [ite_eq_left kind, ite_eq_left kind]
      show ([Tree.leaf w', v].find? (·.prod == "place")).getD k = v
      rw [found] <;> rfl
    · rw [ite_eq_right kind, ite_eq_right kind]
  exact ⟨by rw [stmt]; exact is0, v, kids, isPlace, origin⟩

omit reads laws hf map here hs b w in
/-- On other second rows restoring the held operands recovers the children. -/
theorem second_back {scope : List (String × String)} (R : Root s0.stmt) (atoms : HeldAtoms m.held)
    (moves : partMove? scope s0.stmt = some m)
    (apart : s0.stmt.prod = "let_stmt" → ∀ k ∈ s0.stmt.kids, k.prod ≠ "place") : Back s0 m m.stmt := by
  have all : ∀ e ∈ rowExprs s0.stmt, Written e := fun e he => row_written R he
  obtain ⟨e, he, a, ha, moved⟩ := partMove_moves moves
  obtain ⟨_, prod, whole⟩ := restored moves all (R.derived.imp fun _ h => h.fit) R.derived.self
    apart
  have other : s0.stmt.prod ≠ "atom" ∧ s0.stmt.prod ≠ "callee" := by
    constructor <;> intro is <;>
    · unfold rowExprs at he
      rw [is] at he
      have he : e ∈ ([] : List Tree) := he
      cases he
  refine ⟨atoms, prod, ?_, .inr ⟨e, he, a, ha, moved⟩,
    .inr fun kind _ found => second_unsaved moves all (R.derived.imp fun _ h => h.fit) kind found⟩
  rw [← kids_back (by rw [prod]; exact other.1) (by rw [prod]; exact other.2), whole]

omit b in
/-- What the source says of the statement a second row carries out. -/
theorem types_second {scope : List (String × String)} (moves : partMove? scope s0.stmt = some m) :
    RowTypes prm sp src f pos P rd (nameTy sp f pos m rootTy) m.stmt := by
  have R := root_of (stmt_derived reads hf hs)
  by_cases apart : s0.stmt.prod = "let_stmt" ∧ ∃ p ∈ s0.stmt.kids, p.prod = "place"
  · obtain ⟨is0, p, mem, place⟩ := apart
    obtain ⟨is, v, kids, isPlace, origin⟩ := second_place R w.atoms moves is0 mem place
    refine types_place reads hf map here hs is0 mem place is kids isPlace ?_
    rcases origin with same | ⟨y, rfl, held, moved⟩
    · exact place_back reads laws hf map here hs w is0 mem place same
    intro t u fld ht hu _
    have named : nameTy sp f pos m rootTy y.text = some t := by
      unfold nameTy
      rw [held]
      show operandTy sp f pos (heldAtom (.node "atom" [wordLeaf "move", p])) = some t
      unfold heldAtom
      rw [ite_eq_left moved]
      exact ht
    refine ⟨fun x steps held path t' u' hk below start walk => ?_, fun x above s rest _ _ _ _ _ _ _ hk => ?_⟩
    · have hk : [Tree.node "pbase" [.leaf y]] = .node "pbase" [.leaf x] :: steps := hk
      cases hk
      obtain ⟨off, as⟩ := below
      have off : held = false := off.symm
      subst off
      have start : nameTy sp f pos m rootTy y.text = some t' := start
      rw [named] at start
      cases start
      cases path with
      | nil => exact walk
      | cons _ _ => exact absurd as (fun h => h)
    · have hk : [Tree.node "pbase" [.leaf y]] = .node "pbase" [.leaf x] :: (above ++ s :: rest) := hk
      have none_ := (List.cons.inj hk).2
      cases above <;> cases none_
  · have noPlace : s0.stmt.prod = "let_stmt" → ∀ k ∈ s0.stmt.kids, k.prod ≠ "place" :=
      fun is k hk place => apart ⟨is, k, hk, place⟩
    exact types_apart reads laws hf map here hs (second_back R w.atoms moves noPlace) w noPlace

end Row

end Kernel.DescribeProof.RootTypes
