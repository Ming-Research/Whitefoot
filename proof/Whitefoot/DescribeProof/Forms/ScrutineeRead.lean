module

public import Whitefoot.DescribeProof.Forms.MatchRows
public import Whitefoot.DescribeProof.Forms.RowRead
public import Whitefoot.DescribeProof.Forms.Formals
public import Whitefoot.DescribeProof.Forms.Params
public import Whitefoot.DescribeProof.Forms.Scopes

/-!
# The scrutinee of a match at either of its rows (part L8, #2122)

A match evaluates its scrutinee by its own row, or by the second row over a value
the first one held. `RowRead.scrutinee` gives the scrutinee at such a row, with the
one the source wrote for it, and `reads_own` what a row's names are.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DeliveryProof

/-- The statement matches on a value, or binds the value of a match. -/
def IsMatch (s : Tree) : Prop :=
  s.prod = "match_stmt" ∨
    (s.prod = "let_stmt" ∧ formOf s = none ∧ ∃ v, valueForm? s = some v ∧ v.prod = "value_match")

section Reads

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {fn : SourceFn} {pos : SPos} {s0 s : Tree} {pm : PartMove} {rd : ActReads σ} {written : Tree → Tree}

/-- The scrutinee of the row's match is the source's with the held values written
back, and dispatches on the same place. What it reaches through a reference, or
moves, is a place. -/
theorem RowRead.scrutinee (r : RowRead sp fn pos s0 pm s rd written) (reads : StateReading src prm sp bound)
    (hf : fn ∈ src.fns) (stands : stmtAt fn.body pos = some s0) (kind : IsMatch s) :
    ∃ c, Matches s c ∧ Matches s0.stmt (written c) ∧ written (dispatchedExpr c) = dispatchedExpr (written c) ∧
      (∀ p, scrutineeThrough? c = some p → ∃ ps, p = .node "place" ps) ∧
      ∀ w p, c.kids = [.node "atom" [.leaf w, p]] → ∃ ps, p = .node "place" ps := by
  have grown := grown_at reads hf stands
  obtain ⟨c, is, is0⟩ : ∃ c, Matches s c ∧ Matches s0.stmt (written c) := by
    rcases kind with kind | ⟨kind, form, v, value, test⟩
    · have kind0 : s0.stmt.prod = "match_stmt" := r.back.prod.symm.trans kind
      obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind0
      obtain ⟨a, e, rest, rfl⟩ := matched_kids (.inl rfl) (grown _ _ eq)
      have expr0 : s0.stmt.kids.find? (·.prod == "expr") = some (.node "expr" e) := by
        rw [eq]
        simp [Tree.prod, Tree.kids]
      obtain ⟨c, expr, back⟩ := r.found expr0
      exact ⟨c, .inl ⟨kind, expr⟩, .inl ⟨kind0, by rw [back]; exact expr0⟩⟩
    · have kind0 : s0.stmt.prod = "let_stmt" := r.back.prod.symm.trans kind
      have form0 : formOf s0.stmt = none := (RootTypes.form_back r.back kind).symm.trans form
      have value0 : valueForm? s0.stmt = some (written v) := by
        rw [RootTypes.value_back r.back kind, value, r.same] <;> rfl
      have test0 : (written v).prod = "value_match" := (r.prod v).trans test
      obtain ⟨ks, eq⟩ := node_of_prod (by decide) test0
      obtain ⟨a, e, rest, rfl⟩ := matched_kids (.inr rfl) (grown.value value0 _ _ eq)
      obtain ⟨_, c, expr, back⟩ := r.inner (q := "expr") (c := .node "expr" e) eq (by decide) (by decide)
        (by simp [Tree.prod])
      refine ⟨c, .inr ⟨kind, form, v, value, test, expr⟩, .inr ⟨kind0, form0, written v, value0, test0, ?_⟩⟩
      rw [eq, back]
      simp [Tree.prod, Tree.kids]
  have root := RootTypes.root_of (RootTypes.stmt_derived reads hf stands)
  obtain ⟨_, _, _, _, _, _, only⟩ := RootTypes.matched_back r.back root (RootTypes.matched_kind is.test)
  obtain ⟨_, only⟩ := only (written c) is0.expr
  obtain ⟨whole, through⟩ := RootTypes.dispatched_back r.back.atoms is.prod
    (r.back.plain.imp id fun ⟨e, he, moves⟩ => by
      rw [only e he, r.same] at moves
      exact moves)
  rw [← r.same] at whole through
  have grown0 := is0.grown grown
  refine ⟨c, is, is0, whole, fun p named => ?_, fun w p kids => ?_⟩
  · obtain ⟨p0, named0⟩ := Option.isSome_iff_exists.1 (through.symm.trans (by rw [named]; rfl))
    have shown : dispatchedExpr c = placeExpr p := by
      unfold dispatchedExpr
      rw [named] <;> rfl
    have shown0 : dispatchedExpr (written c) = placeExpr p0 := by
      unfold dispatchedExpr
      rw [named0] <;> rfl
    rw [shown, shown0, r.place] at whole
    have same : written p = p0 := by simpa [placeExpr, atomExpr] using whole
    obtain ⟨ps, eq⟩ := through_place grown0 named0
    exact node_of_prod (by decide) (show p.prod = "place" by rw [← r.prod p, same, eq] <;> rfl)
  · cases moved : movedWhole? "atom" [.leaf w, p] with
    | some x =>
      obtain ⟨_, _, _, eq, _⟩ := RootTypes.moved_whole moved
      simp only [List.cons.injEq, and_true] at eq
      exact ⟨_, eq.2⟩
    | none =>
      have prod := is.prod
      have kids0 : (written c).kids = [.node "atom" [.leaf w, written p]] := by
        rw [r.same, RootTypes.kids_back (by rw [prod]; decide) (by rw [prod]; decide), kids, List.map_cons,
          List.map_nil, RootTypes.written_kept moved (by decide), List.map_cons, List.map_cons, List.map_nil,
          RootTypes.written_leaf]
      obtain ⟨ps, eq⟩ := moved_place grown0 kids0
      exact node_of_prod (by decide) (show p.prod = "place" by rw [← r.prod p, eq] <;> rfl)

/-- A row names bindings of the source and values it holds, none a referent, and
measures as the reading does. -/
theorem reads_own (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) {pt : SourcePt} {fuel : Nat}
    (mem : (s, rd, fuel, pt.pos, written) ∈ rowReads prm sp src fn pt) :
    rd.measure = measured? prm src ∧ ∀ x b, rd.base x = some b → ∀ y, b ≠ referentName y := by
  suffices own : rd.measure = measured? prm src ∧ ∀ x b, rd.names.lookup x = some b → referentBinding b = none by
    refine ⟨own.1, fun x b base y is => ?_⟩
    subst is
    have off := constantOfRoot_referentName y
    have named := own.2 x _ (ActReads.base_own base off)
    rw [referentBinding_referentName] at named
    cases named
  have scope : ∀ x b, (scopeAt fn pt.pos).lookup x = some b → referentBinding b = none := fun x b look =>
    (scopeAt_own (params_own reads hf) pt.pos (x, b) (StateProof.mem_of_lookup _ look)).1
  unfold rowReads at mem
  split at mem
  · cases mem
  · dsimp only at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with eq | mem
      · simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl, _, _, rfl⟩ := eq
        exact ⟨rfl, scope⟩
      · obtain ⟨m, hm, eq⟩ := List.mem_map.1 mem
        simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl, _, _, rfl⟩ := eq
        refine ⟨rfl, fun x b look => ?_⟩
        rcases List.mem_append.1 (StateProof.mem_of_lookup _ look) with held | own
        · obtain ⟨z, _, same⟩ := List.mem_map.1 held
          cases same
          exact binder_own _ _
        · exact (scopeAt_own (params_own reads hf) pt.pos (x, b) own).1
    · split at mem
      · have eq := List.mem_singleton.1 mem
        simp only [Prod.mk.injEq] at eq
        have long := congrArg List.length eq.2.2.2.1
        simp at long
      · cases mem

/-- The acts of a binding on its own are none, and it is a root by its name. -/
theorem binding_place {tag : String} {near : Nat} {x : Tok} {acts : List (Act σ)} {q : PlaceAt}
    (place : placeActs rd tag near (.node "place" [.node "pbase" [.leaf x]]) = some (acts, q)) :
    acts = [] ∧ ∃ b, q.root = some b ∧ rd.base x.text = some b := by
  cases near with
  | zero => simp [placeActs] at place
  | succ n =>
    unfold placeActs at place
    simp only [Tree.kids] at place
    obtain ⟨b, look, place⟩ := Option.bind_eq_some_iff.1 place
    change some (([] : List (Act σ)), ({ root := some b, path := [] } : PlaceAt)) = some (acts, q) at place
    cases place
    exact ⟨rfl, b, rfl, look⟩

end Reads

/-! ## What the acts of an expression leave alone -/

section Eats

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
  {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}

/-- The acts of an expression are an operand's, or an exchange's, which name the
unit value last. -/
theorem expr_eats (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) :
    Eating acts ∨ ∃ pre ty, acts = pre ++ [.lit name .unit ty] ∧ x = name := by
  have flat : ∀ {α : Type} {l : List α} {g : α → List (Act σ)}, (∀ y ∈ l, Eating (g y)) → Eating (l.flatMap g) := by
    intro _ _ _ each a mem
    obtain ⟨y, there, mem⟩ := List.mem_flatMap.1 mem
    exact each y there a mem
  have atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => Eating x.1 := (walks_eat rd fuel).atom
  have operands : ∀ (as : List Tree),
      Gives ((as.zipIdx).mapM fun (a, i) => atomActs rd s!"{name} operand {i}" fuel a)
        fun parts => ∀ y ∈ parts, Eating y.1 := fun as => gives_mapM _ fun ⟨_, _⟩ _ => atom _ _
  suffices Gives (exprActs prm sp src rd truth fuel name e) fun y =>
      Eating y.1 ∨ ∃ pre ty, y.1 = pre ++ [.lit name .unit ty] ∧ y.2 = name from this _ h
  unfold exprActs
  dsimp only
  split
  · refine gives_bind (atom _ _) fun ⟨_, _⟩ ha => ?_
    refine gives_bind (atom _ _) fun ⟨_, _⟩ hb => ?_
    exact gives_bind (gives_any _) fun _ _ => gives_some (.inl (eating_append (eating_append ha hb) (eating_one rfl)))
  · exact (atom _ _).imp fun _ => .inl
  · exact gives_bind (operands _) fun _ h => gives_some (.inl (eating_append (flat h) (eating_one rfl)))
  · split
    · split
      · exact gives_none
      · refine gives_bind (operands _) fun _ h => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some (.inl (eating_append (flat h) (eating_one rfl)))
    · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      dsimp only
      unfold exchangeActs
      refine gives_bind (gives_any _) fun ⟨as, _⟩ _ => ?_
      refine gives_bind (gives_any _) fun ⟨bs, _⟩ _ => ?_
      refine gives_bind (gives_any _) fun ty _ => ?_
      refine gives_bind (gives_any _) fun a _ => ?_
      refine gives_bind (gives_any _) fun b _ => ?_
      refine gives_bind (gives_any _) fun c _ => ?_
      refine gives_bind (gives_any _) fun d _ => ?_
      exact gives_some (.inr ⟨as ++ bs ++ [a, b, c, d], ty, by simp, rfl⟩)
    · exact gives_bind (gives_any _) fun _ _ => gives_some (.inl (eating_one rfl))
    · refine gives_bind (operands _) fun _ h => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some (.inl (eating_append (flat h) (eating_one rfl)))
    · exact gives_none
  · exact gives_none

open StateProof StateProof.Growing in
/-- What the name of a literal made last has is the literal. -/
theorem last_literal (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {pre : List (Act σ)} {w : Owned}
    {ty : σ.Ty} (formed : st.actsFormed (pre ++ [.lit name w ty]) = true) {v : SValuation} {h : Held}
    (got : contentIn (evalAll σ v (st.applyAll (pre ++ [.lit name w ty])))
      ((st.applyAll (pre ++ [.lit name w ty])).canon name) = some h) : h = .owned w := by
  have after := RootTypes.applyAll_wf laws (StateProof.Extend.wellFormed_iff.1 wf) formed
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have one := formed.2
  simp only [State.actsFormed, Bool.and_true] at one
  rw [State.applyAll_append] at got after
  generalize st.applyAll pre = T at got after one
  obtain ⟨new, alias_, _⟩ := fresh_parts (show T.fresh name = true from one)
  have alias_ : T.aliases.lookup name = none := Option.isNone_iff_eq_none.mp alias_
  have wf' : (T.addValue name (.lit w) ty).WellFormed = true := StateProof.Extend.wellFormed_iff.2 after
  have got : contentIn (evalAll σ v (T.addValue name (.lit w) ty)) ((T.addValue name (.lit w) ty).canon name) =
    some h := got
  rw [addValue_canon_self alias_] at got
  have mem : (⟨name, .val (.lit w), ty⟩ : SNode σ) ∈ (T.addValue name (.lit w) ty).nodes := by
    rw [addValue_new_nodes T name _ ty new]
    exact List.mem_cons_self
  exact (Option.some.inj (show some (Held.owned w) = some h from val_content wf' mem rfl got)).symm

end Eats

end Kernel.FormsProof
