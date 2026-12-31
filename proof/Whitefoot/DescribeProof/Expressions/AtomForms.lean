module

public import Whitefoot.DescribeProof.Expressions.Atoms
public import Whitefoot.DescribeProof.Expressions.EdgeTypes
public import Whitefoot.DescribeProof.Expressions.OwnNames
public import Whitefoot.DescribeProof.Expressions.Operands

/-!
# The atoms that are a literal or a `move` (part L8, #2182)

Two of the atoms, whatever walks them. A literal's token is
one of a declaration (`literal_token`), so its value has the type the reading
gives it (`literal_taken`). A `move` has acts only where its place is a name
(`moved_name`), which stands for an ordinary root of the function's own
(`OnEdge.named`); the move takes the binding whole (`move_taken`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open DeliveryProof (Desc mem_bracedBlocks)
open RootTypes

/-! ## The token of a literal -/

section Tokens

variable {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {fn : SourceFn}

theorem desc_tokens {u g : Tree} (h : Desc u g) : ∀ {t : Tok}, t ∈ u.tokens → t ∈ g.tokens := by
  induction h with
  | refl => exact fun is => is
  | kid mem _ ih =>
    intro t is
    simp only [Tree.tokens]
    exact DeliveryProof.mem_tokensList.2 ⟨_, mem, ih is⟩

/-- A literal that a statement types is one of its leaves. -/
theorem literal_desc {t : Tok} {g : Tree} (mem : Tree.node "expr" [.node "atom" [.leaf t]] ∈ typedTrees g) :
    Desc (.leaf t) g := by
  have inner : Desc (.leaf t) (.node "atom" [.leaf t]) := .kid List.mem_cons_self (.refl _)
  rcases typedTrees_cases mem with mem | extra
  case inr =>
    obtain ⟨_, eq, _, _, _⟩ := extra
    cases eq
  unfold sourceTrees statementParts at mem
  dsimp only at mem
  simp only [List.mem_append] at mem
  rcases mem with (((h | h) | h) | h) | h
  · exact (Desc.kid List.mem_cons_self inner).trans (own_desc (List.mem_filter.1 h).1)
  · obtain ⟨n, hn, e⟩ := List.mem_map.1 h
    have e : Tree.node "expr" [n] = .node "expr" [.node "atom" [.leaf t]] := e
    cases e
    exact inner.trans (own_desc (List.mem_filter.1 hn).1)
  · obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    have e : Tree.node "expr" [.node "atom" [p]] = .node "expr" [.node "atom" [.leaf t]] := e
    cases e
    exact absurd (eq_of_beq (List.mem_filter.1 hp).2) (by simp [Tree.prod])
  · obtain ⟨w, _, e⟩ := List.mem_map.1 h
    have e : Tree.node "expr" [.node "atom" [.node "borrow_expr" [wordLeaf "&", w]]] =
      .node "expr" [.node "atom" [.leaf t]] := e
    cases e
  · obtain ⟨a, _, h⟩ := List.mem_filterMap.1 h
    obtain ⟨run, formed, e⟩ := Option.map_eq_some_iff.1 h
    have e : Tree.node "expr" [.node "atom" [run.base]] = .node "expr" [.node "atom" [.leaf t]] := e
    have base : run.base = .leaf t := by simpa using e
    unfold borrowedRun at formed
    split at formed
    · rw [run_base formed] at base
      cases base
    · cases formed

/-- A literal a function types is a token of a declaration. -/
theorem literal_token (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns) {q : SPos} {t : Tok}
    (mem : (q, Tree.node "expr" [.node "atom" [.leaf t]]) ∈ typedExprs fn) : ∃ d ∈ source.decls, t ∈ d.tokens := by
  obtain ⟨d, hd, _, rfl⟩ := reads.functions fn hf
  refine ⟨d, hd, ?_⟩
  have down : Down (fun u : Tree => ∀ tok ∈ u.tokens, tok ∈ d.tokens) := by
    intro n k h hk tok is
    exact h tok (desc_tokens (by
      cases n with
      | leaf _ => cases hk
      | node p ks => exact .kid hk (.refl k)) is)
  have body : ∀ s ∈ (readFn d).body, ∀ tok ∈ s.tokens, tok ∈ d.tokens := by
    intro s hs
    have hs := (List.mem_filter.1 hs).1
    cases e : bracedBlocks d.kids with
    | nil =>
      rw [e] at hs
      cases hs
    | cons b l =>
      rw [e] at hs
      exact down d s (fun _ is => is) (mem_bracedBlocks (by rw [e]; exact List.mem_cons_self) hs)
  unfold typedExprs statementsOf at mem
  obtain ⟨⟨pos, s⟩, hs, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨_, _, at_⟩ := List.mem_filterMap.1 hs
  obtain ⟨_, at_, e⟩ := Option.map_eq_some_iff.1 at_
  cases e
  have here := down_stmt down (down_stmtAt down body at_)
  rcases List.mem_append.1 mem with mem | mem
  · obtain ⟨e, he, eq⟩ := List.mem_map.1 mem
    cases eq
    have leaf := desc_tokens (literal_desc he) (t := t) (by simp [Tree.tokens])
    unfold beforeGuard at leaf
    simp only [Tree.tokens] at leaf
    obtain ⟨k, hk, is⟩ := DeliveryProof.mem_tokensList.1 leaf
    exact down _ k here ((List.takeWhile_sublist _).subset hk) t is
  · obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨e, he, eq⟩ := List.mem_map.1 mem
    cases eq
    have kid : g ∈ s.stmt.kids := guard_kid (Option.mem_toList.1 hg)
    exact down _ g here kid t (desc_tokens (literal_desc he) (by simp [Tree.tokens]))

/-- A reading of a statement writes a literal as it is, and types it as the
source does. -/
theorem reading_literal {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos}
    {written : Tree → Tree} (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) (t : Tok) :
    rd.litTy = sp.litTy ∧
      written (atomExpr (.node "atom" [.leaf t])) = .node "expr" [.node "atom" [.leaf t]] := by
  unfold rowReads at listed
  split at listed
  · cases listed
  · dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      exact ⟨rfl, rfl⟩
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, _, is⟩ := List.mem_map.1 listed
        cases is
        refine ⟨rfl, ?_⟩
        rw [written_expr, written_single, written_leaf]
        rfl
      · split at listed
        · cases List.mem_singleton.1 listed
          exact ⟨rfl, rfl⟩
        · cases listed

/-- The acts and the rows of a statement read alike how a subscript selects of a
map. -/
theorem reading_key {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos}
    {written : Tree → Tree} (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) :
    rd.key = prm.key source := by
  unfold rowReads at listed
  split at listed
  · cases listed
  · dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      rfl
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, _, is⟩ := List.mem_map.1 listed
        cases is
        rfl
      · split at listed
        · cases List.mem_singleton.1 listed
          rfl
        · cases listed

theorem reading_storage {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos}
    {written : Tree → Tree} (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) :
    rd.storage = prm.storage source := by
  unfold rowReads at listed
  split at listed
  · cases listed
  · dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      rfl
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, _, is⟩ := List.mem_map.1 listed
        cases is
        rfl
      · split at listed
        · cases List.mem_singleton.1 listed
          rfl
        · cases listed

end Tokens

/-! ## The place of a `move` -/

section Moves

variable {σ : StateSetting} {rd : ActReads σ}

theorem steps_path {fuel j : Nat} {name : String} {s : Tree} {rest : List Tree} {as : List (Act σ)} {path : SPath}
    (h : stepsActs rd name fuel j (s :: rest) = some (as, path)) : path ≠ [] := by
  cases fuel with
  | zero =>
    unfold stepsActs at h
    cases h
  | succ fuel =>
    unfold stepsActs at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact List.cons_ne_nil _ _)
      | (obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h
         cases h
         exact List.cons_ne_nil _ _)

/-- A `move` that has acts is one of a name. -/
theorem moved_name {fuel : Nat} {name x : String} {o : Tok} {p : Tree} {acts : List (Act σ)}
    (gives : atomActs rd name fuel (.node "atom" [.leaf o, p]) = some (acts, x)) :
    ∃ pr t r n, fuel = n + 2 ∧ p = .node pr [.node "pbase" [.leaf t]] ∧ List.lookup t.text rd.names = some r := by
  cases fuel with
  | zero =>
    unfold atomActs at gives
    cases gives
  | succ fuel =>
    have h : ((placeActs rd name fuel p).bind fun (as, q) =>
        match q.root, q.through with
        | some root, none =>
          if q.path.isEmpty then
            some (as ++ [Act.read name root [], .write root [] .consumed (name ++ " consumed")], name)
          else none
        | _, _ => none) = some (acts, x) := by
      unfold atomActs at gives
      exact gives
    obtain ⟨⟨as, q⟩, found, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · next root rooted direct =>
      split at h
      · next whole =>
        have whole := List.isEmpty_iff.1 whole
        cases fuel with
        | zero =>
          unfold placeActs at found
          cases found
        | succ fuel =>
          unfold placeActs at found
          split at found
          · next t steps kids =>
            obtain ⟨r, scope, found⟩ := Option.bind_eq_some_iff.1 found
            dsimp only at found
            split at found
            · obtain ⟨⟨_, _⟩, _, found⟩ := Option.bind_eq_some_iff.1 found
              obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
              obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
              obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
              cases found
              cases rooted
            · split at found
              · split at found
                · obtain ⟨_, _, found⟩ := Option.map_eq_some_iff.1 found
                  cases found
                  cases direct
                · obtain ⟨⟨_, path⟩, steps, found⟩ := Option.map_eq_some_iff.1 found
                  cases found
                  exact absurd whole (steps_path steps)
              · cases p with
                | leaf _ => cases kids
                | node pr ks =>
                  have kids : ks = [.node "pbase" [.leaf t]] := kids
                  subst kids
                  exact ⟨pr, t, r, fuel, rfl, rfl, scope⟩
          · cases found
      · cases h
    · cases h

end Moves

/-! ## The two atoms -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop} {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

/-- The acts of an expression that is an atom are the atom's. -/
theorem exprActs_atom {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {rd : ActReads σ} {truth : σ.Ty} {fuel : Nat} {name : String} {ak : List Tree} :
    exprActs prm sp source rd truth fuel name (atomExpr (.node "atom" ak)) =
      atomActs rd name fuel (.node "atom" ak) := by
  have kids : (atomExpr (.node "atom" ak)).kids = [.node "atom" ak] := rfl
  unfold exprActs
  rw [kids] <;> rfl

theorem literal_taken (given : OperandPremises env start received m prior s f K fn rd q
    written) {fuel : Nat} {t : Tok}
    (typed : (q, written (atomExpr (.node "atom" [.leaf t]))) ∈ typedExprs fn) :
    AtomTaken K rd fuel (.node "atom" [.leaf t]) := by
  intro fuel' name acts x gives later st b held acc k edge _ stands
  obtain ⟨w, permits, h⟩ := given.premises
  obtain ⟨tree, n, listed⟩ := given.reads
  have along := (given.edge edge).next
  have type := along.typed h.accepts h.reads h.laws given.fn_ listed typed (exprActs_atom.trans gives)
  obtain ⟨litTy, is⟩ := reading_literal listed t
  rw [is] at typed
  obtain ⟨d, decl, mem⟩ := literal_token h.reads (List.mem_of_find?_eq_some given.fn_) typed
  cases fuel with
  | zero =>
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names 0 (.node "atom" [.leaf t]) :
        (Held → Row Q) → Row Q) = fun _ => .outside "an atom nested deeper than its tokens" := by
      funext k
      rw [withAtom]
    rw [walk]
    exact .inr (.outside (by decide +kernel))
  | succ fuel =>
    cases fuel' with
    | zero =>
      unfold atomActs at gives
      cases gives
    | succ fuel' =>
      have kids : (Tree.node "atom" [.leaf t]).kids = [.leaf t] := rfl
      exact .inr (literal_evaluated h.laws (along.formed h.accepts h.reads h.laws).1 kids type
        (fun v ty value given =>
          have typed := h.reads.literals d decl t mem v ty value (by rw [← litTy]; exact given)
          Bool.and_eq_true_iff.2 ⟨StateProof.inTypeRange_of_typed h.laws typed, typed⟩) gives
        (along.formed h.accepts h.reads h.laws).2 stands)

theorem move_taken (given : OperandPremises env start received m prior s f K fn rd q
    written) {fuel : Nat} {o : Tok} {p : Tree}
    (typed : (q, written (atomExpr (.node "atom" [.leaf o, p]))) ∈ typedExprs fn) :
    AtomTaken K rd fuel (.node "atom" [.leaf o, p]) := by
  intro fuel' name acts x gives later st b held acc k edge placed stands
  obtain ⟨w, permits, h⟩ := given.premises
  obtain ⟨tree, n, listed⟩ := given.reads
  obtain ⟨pr, t, r, less, rfl, rfl, scope⟩ := moved_name gives
  have along := (given.edge edge).next
  have formed := along.formed h.accepts h.reads h.laws
  have type := along.typed h.accepts h.reads h.laws given.fn_ listed typed (exprActs_atom.trans gives)
  obtain ⟨own, named⟩ := along.named h.accepts h.reads h.laws given.fn_ listed scope
  have kids : (Tree.node "atom" [.leaf o, .node pr [.node "pbase" [.leaf t]]]).kids =
    [.leaf o, .node pr [.node "pbase" [.leaf t]]] := rfl
  generalize Tree.node "atom" [.leaf o, .node pr [.node "pbase" [.leaf t]]] = a at type gives stands kids ⊢
  cases fuel with
  | zero =>
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names 0 a : (Held → Row Q) → Row Q) =
        fun _ => .outside "an atom nested deeper than its tokens" := by
      funext k
      rw [withAtom]
    rw [walk]
    exact .inr (.outside (by decide +kernel))
  | succ fuel =>
  cases fuel with
  | zero =>
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (0 + 1) a : (Held → Row Q) → Row Q) =
        fun _ => .outside "a place nested deeper than its tokens" := by
      funext k
      rw [withAtom_move kids, withPlace]
    rw [walk]
    exact .inr (.outside (by decide +kernel))
  | succ fuel =>
  cases fuel with
  | zero =>
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (0 + 1 + 1) a : (Held → Row Q) → Row Q) =
        fun _ => .outside "a place nested deeper than its tokens" := by
      funext k
      rw [withAtom_move kids]
      simp only [withPlace, Tree.kids, scope, withSteps]
    rw [walk]
    exact .inr (.outside (by decide +kernel))
  | succ fuel =>
    exact .inr (move_evaluated h.laws formed.1 kids scope gives edge formed.2 type own named
      (fun v before covers => placed v before covers _ _ scope) stands)

end DescribeProof
end Kernel
