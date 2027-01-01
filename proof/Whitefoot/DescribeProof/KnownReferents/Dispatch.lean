module

public import Whitefoot.DescribeProof.KnownReferents.Syntax

/-!
# Reading the scrutinee of a match (part L8, #2193)

A match on a borrow dispatches on a read of the place, but the place
still satisfies the stronger condition for a borrow. A match through
a reference has a nonempty path, so cannot read a bare binding either.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Back matched matched_back root_of stmt_derived found_prod)
open _root_.Kernel.DescribeProof.Formed (Gives)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
  {s s0 e p : Tree} {F : Fixes} {A : Tree → Prop} {fuel : Nat} {tmp v : String}

theorem Args.atom {ks : List Tree} (h : Args A e) (eq : e.kids = [.node "atom" ks]) : A (.node "atom" ks) := by
  apply h
  rw [operandsOf, eq]
  exact List.mem_cons_self

structure Dispatch (F : Fixes) (rd : ActReads σ) (A : Tree → Prop) (e : Tree) : Prop where
  args : Args A e
  read : Args A (dispatchedExpr e)
  through : ∀ p, scrutineeThrough? e = some p → PathInput F rd A false p

theorem dispatch (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
    (hs : stmtAt f.body q = some s0) (b : Back s0 m s) (names : RowNames prm src sp f q m rd)
    (kind : (testKind? s).getD s.prod = "match_stmt")
    (expr : (matched s).kids.find? (·.prod == "expr") = some e) :
    Dispatch (sourceFixes prm src sp f) rd (Operand f q m) e := by
  have R := root_of (stmt_derived reads hf hs)
  obtain ⟨_, other, node, _, _, kids, only⟩ := matched_back b R (RootTypes.matched_kind kind)
  have found : (matched s0.stmt).kids.find? (·.prod == "expr") = some (m.written e) := by
    rw [kids, RootTypes.find_back b.atoms, expr] <;> rfl
  have seen := stmt_seen reads hf hs other node (only _ found).1
  have ok := seen_args b.atoms seen (found_prod expr)
  have I := source_inputs reads hf names
  refine ⟨ok, ?_, ?_⟩
  · unfold dispatchedExpr
    split
    · next place through =>
      obtain ⟨is, own⟩ := RootTypes.back_dispatch reads hf hs b kind expr through
      intro a ha
      have ha : a ∈ [Tree.node "atom" [place]] := ha
      cases List.mem_singleton.1 ha
      exact .part is (stmt_seen reads hf hs other node own)
    · exact ok
  · intro p through
    unfold scrutineeThrough? at through
    split at through
    · next amp place hk =>
      cases through
      exact I.borrow _ _ _ (ok.atom hk) rfl
    · next place hk =>
      split at through
      · next test =>
        cases through
        intro x steps shape
        obtain ⟨start, offsets⟩ := I.read _ _ (ok.atom hk) rfl x steps shape
        refine ⟨fun r hr whole => .inr ?_, offsets⟩
        rcases start r hr whole with ⟨_, rfl⟩ | first
        · rw [shape] at test
          simp at test
        · exact first
      · cases through
    · cases through

/-- A match holds and drops only temporaries. A payload formed by
reference cannot have a fixed binding as its root. -/
structure MatchOK (F : Fixes) (m : Matched σ) : Prop where
  hold : Walks F m.hold
  drop : Walks F m.drop
  root : ∀ y, m.through = some y → ∀ r, m.root = some r → ¬F.Whole r

theorem MatchOK.payload {m : Matched σ} (ok : MatchOK F m) (name variant field : String) :
    Gives (m.payload name variant field) (Calm F) := by
  unfold Matched.payload
  split
  · exact Formed.gives_map (Formed.gives_any _) fun _ _ => trivial
  · next ref root refEq rootEq =>
    exact Formed.gives_map (Formed.gives_any _) fun _ _ => ok.root ref refEq root rootEq
  · split
    · exact Formed.gives_some trivial
    · exact Formed.gives_map (Formed.gives_any _) fun _ _ => trivial

/-- A call names no place to dispatch on. -/
theorem called_through {caller : String} {dc : DeclaredCall σ} (called : declaredCall? prm sp src caller e = some dc) :
    scrutineeThrough? e = none := by
  have no : ∀ ak, e.kids ≠ [.node "atom" ak] := by
    intro ak atom
    unfold declaredCall? callOf instanceOf? at called
    rw [atom] at called
    cases called
  unfold scrutineeThrough?
  split
  · next hk => exact absurd hk (no _)
  · next hk => exact absurd hk (no _)
  · rfl

/-- A match through a reference gives each binder a reference to the payload: of
the place's root, or below the reference that reaches it. -/
theorem matched_parts {refOf : σ.Ty → Option σ.Ty} (through : scrutineeThrough? e = some p) (is : p.prod = "place") :
    Gives (matchedOf rd refOf fuel tmp v e) fun m => ∀ name variant field take,
      m.payload name variant field = some take → MakesPart F take name := by
  have shape : (dispatchedExpr e).kids = [.node "atom" [p]] := by
    rw [dispatchedExpr, through]
    rfl
  unfold matchedOf
  extract_lets byRef place
  have on : byRef = true := by simp [byRef, through]
  have good : ∀ p, Gives (place p) fun m => ∀ name variant field take,
      m.payload name variant field = some take → MakesPart F take name := by
    intro p
    simp only [place]
    refine Formed.gives_bind (Formed.gives_any _) fun ⟨_, at_⟩ _ => ?_
    dsimp only
    cases hx : at_.through.or (if byRef then some v else none) with
    | none => cases h : at_.through <;> simp [h, on] at hx
    | some y =>
      cases root : at_.root with
      | none =>
        refine Formed.gives_some fun name variant field take pay => ?_
        unfold Matched.payload at pay
        simp only [on, Bool.not_true, Bool.false_eq_true, ite_false] at pay
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 pay
        exact .inr (.inl ⟨_, _, _, rfl⟩)
      | some r =>
        refine Formed.gives_some fun name variant field take pay => ?_
        unfold Matched.payload at pay
        simp only at pay
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 pay
        exact .inl ⟨_, _, _, rfl⟩
  split
  · next w p' hk =>
    rw [shape] at hk
    cases hk
  · next p' hk =>
    rw [shape] at hk
    have same : p' = p := (List.cons.inj (Tree.node.inj (List.cons.inj hk).1).2).1.symm
    rw [same, ite_eq_left (show (p.prod == "place") = true by rw [is]; rfl)]
    exact good p
  · next no => exact absurd shape (no _)

/-- The reference `take` forms for the name `name` is to a payload of what a run has, and
the acts `A` give the reference to that. -/
def TakesRun (F : Fixes) (A : List (Act σ)) (take : Act σ) (name : String) : Prop :=
  ∃ ref path ty, take = .refPart name ref path ty ∧ State.startsAtOffset path = false ∧ RunMade F A ref

/-- A match on a place in a run takes each payload below the reference the scrutinee was
read through. -/
theorem matched_run {refOf : σ.Ty → Option σ.Ty} {name b : String} {steps : List Tree} {acts : List (Act σ)}
    (through : scrutineeThrough? e = some p) (is : p.prod = "place") (from_ : PlaceFrom F rd p b steps)
    (inside : InRun F rd b steps) (measures : rd.measure = measured? prm src)
    (read : exprActs prm sp src rd σ.truth fuel name (dispatchedExpr e) = some (acts, v)) {k : Nat}
    (most : acts.length - 1 ≤ k) :
    Gives (matchedOf rd refOf fuel tmp v e) fun m => ∀ name variant field take,
      m.payload name variant field = some take → TakesRun F (acts.take k) take name := by
  obtain ⟨pk, rfl⟩ := RootTypes.node_of is (by decide)
  have shape : (dispatchedExpr e).kids = [.node "atom" [.node "place" pk]] := by
    rw [dispatchedExpr, through]
    rfl
  have on : (scrutineeThrough? e).isSome = true := by
    rw [through]
    rfl
  rw [exprActs, shape] at read
  change atomActs rd name fuel (.node "atom" [.node "place" pk]) = some (acts, v) at read
  obtain ⟨named, as, x, rfl, made⟩ := read_run from_ inside measures read
  rw [← named] at made
  have kept : RunMade F ((as ++ [x]).take k) (holder v steps) := by
    have long : as.length ≤ k := by
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel] at most
      exact most
    rw [List.take_append, List.take_of_length_le long]
    exact made.later _
  unfold matchedOf
  extract_lets byRef place
  have good : Gives (place (.node "place" pk)) fun m => ∀ name variant field take,
      m.payload name variant field = some take → TakesRun F ((as ++ [x]).take k) take name := by
    have on : byRef = true := by simp [byRef, through]
    intro m found name variant field take pay
    simp only [place] at found
    obtain ⟨⟨_, at_⟩, got, found⟩ := Option.bind_eq_some_iff.1 found
    have under := (places_made fuel).1 _ _ _ _ _ _ from_ got
    obtain ⟨root, reached, _⟩ := under.within inside
    simp only [root, reached, Option.or_some] at found
    cases found
    unfold Matched.payload at pay
    simp only [on, Bool.not_true, Bool.false_eq_true, ite_false] at pay
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 pay
    refine ⟨_, _, _, rfl, no_offset fun i mem => ?_, kept⟩
    rcases List.mem_append.1 mem with mem | mem
    · exact under.offset i mem
    · cases List.mem_singleton.1 mem
  split
  · next w p' hk =>
    rw [shape] at hk
    cases hk
  · next p' hk =>
    rw [shape] at hk
    have same : p' = .node "place" pk := (List.cons.inj (Tree.node.inj (List.cons.inj hk).1).2).1.symm
    rw [same, ite_eq_left (show ((Tree.node "place" pk).prod == "place") = true from rfl)]
    exact good
  · next no => exact absurd shape (no _)

theorem matched_ok (I : Inputs F rd A) (input : Dispatch F rd A e) {refOf : σ.Ty → Option σ.Ty}
    (held : MatchOK F (Matched.value (σ := σ) tmp v)) :
    Gives (matchedOf rd refOf fuel tmp v e) (MatchOK F) := by
  unfold matchedOf
  extract_lets byRef place
  have good : ∀ p bare, PathInput F rd A bare p → (byRef = true → bare = false) → Gives (place p) (MatchOK F) := by
    intro p bare path strict
    simp only [place]
    refine Formed.gives_bind ((evaluations I fuel).place _ _ path) fun ⟨_, at_⟩ out => ?_
    dsimp only
    cases hx : at_.through.or (if byRef then some v else none) with
    | none =>
      cases at_.root with
      | none => exact Formed.gives_none
      | some _ => exact Formed.gives_some ⟨.nil, .nil, fun _ h => by cases h⟩
    | some y =>
      cases root : at_.root with
      | none => exact Formed.gives_some ⟨.nil, .nil, fun _ _ _ h => by cases h⟩
      | some r =>
        refine Formed.gives_some ⟨.nil, .nil, fun _ _ r' hr => ?_⟩
        have found : at_.root = some r' := root.trans hr
        cases h : at_.through with
        | some z => exact out.2.through z h _ found
        | none =>
          cases on : byRef with
          | true => exact out.2.root (strict on) _ found
          | false => rw [h, on] at hx; cases hx
  split
  · next w p hk => exact good p false (I.move _ _ _ (input.read.atom hk) rfl) (fun _ => rfl)
  · next p hk =>
    split
    · cases through : scrutineeThrough? e with
      | some t =>
        rw [dispatchedExpr, through] at hk
        have hk : [Tree.node "atom" [t]] = [.node "atom" [p]] := hk
        cases hk
        exact good _ false (input.through _ through) (fun _ => rfl)
      | none =>
        have off : byRef = false := by simp [byRef, through]
        exact good p true (I.read _ _ (input.read.atom hk) rfl) (fun on => absurd (off.symm.trans on) (by decide))
    · exact Formed.gives_some held
  · exact Formed.gives_some held

end Kernel.DescribeProof.KnownReferents
