module

public import Whitefoot.DescribeProof.KnownReferents.Dispatch
public import Whitefoot.DescribeProof.KnownReferents.Initializers
public import Whitefoot.DescribeProof.KnownReferents.Parts
public import Whitefoot.DescribeProof.KnownReferents.Results
public import Whitefoot.DescribeProof.KnownReferents.Scopes

/-!
# A match keeps fixed references (part L8, #2193)

An arm binds payloads, never a whole referent: one that a match through a reference
binds refers to a fixed part where the source knows the place matched on, or to a run
where that place is in one. On a consuming match the final write waits until after the payloads have been read.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (matched matched_back stmt_derived)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove}
  {s s0 : Tree} {F : Fixes} {v : String} {as : List (Act σ)}

/-- Each binder of an arm refers to nothing the source fixes, to a fixed part that its
payload gives, or to a run that the acts `A` before the arm give the reference to; `N`
names the arm's versions. -/
def ArmFit (F : Fixes) (s : Tree) (pos : SPos) (A : List (Act σ)) (opt : Option (Matched σ)) (N : Nat → String → String) :
    Prop :=
  ∀ k arm, (armsOf s)[k]? = some arm → ∀ b ∈ armBinders arm, ¬ F.Whole (binderName b.2 (pos ++ [k])) ∨
    F.version (binderName b.2 (pos ++ [k])) (N k s!"version {b.2}") ∧
      (∀ R, ¬ F.refers (binderName b.2 (pos ++ [k])) R) ∧
      (F.part (binderName b.2 (pos ++ [k])) ∧
          (∀ m, opt = some m → ∀ name variant field take, m.payload name variant field = some take →
            MakesPart F take name) ∨
        F.run (binderName b.2 (pos ++ [k])) ∧ ¬ F.part (binderName b.2 (pos ++ [k])) ∧
          ∀ m, opt = some m → ∀ name variant field take, m.payload name variant field = some take → TakesRun F A take name)

/-- No arm binds a reference to the whole of a root. -/
theorem arm_no_root (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (hs : stmtAt f.body q = some s0)
    (orig : (matched s0.stmt).prod = "match_stmt" ∨ (matched s0.stmt).prod = "value_match") {r R : String}
    (site : AtStmt f r q) : ¬ Points f r R := by
  intro point
  have D := stmt_derived reads hf hs
  have origin := Points.localOrigin reads hf point site hs
  unfold matched at orig
  cases form : valueForm? s0.stmt with
  | none =>
    rw [form, Option.getD_none] at orig
    rcases origin with ⟨is, _⟩ | ⟨_, ⟨is, _⟩, _⟩ <;> rw [is] at orig <;> exact absurd orig (by decide)
  | some t =>
    obtain ⟨is, mem, right⟩ := RootTypes.value_right form
    rcases origin with ⟨bad, _⟩ | ⟨_, init, _⟩
    · exact absurd (bad.symm.trans is) (by decide)
    obtain ⟨_, _, _, _, _, _, _, _, _, found, _⟩ := init
    have ne : "ordinary_let_rhs" ≠ t.prod := by
      intro eq
      rw [form, Option.getD_some, ← eq] at orig
      exact absurd orig (by decide)
    rw [RootTypes.let_alone D.self is mem (RootTypes.right_part _ right) (by decide) ne] at found
    cases found

/-- A scrutinee that names a place moves no part, so the row reads it in the source scope. -/
theorem matched_direct {rd : ActReads σ} {e p : Tree} (direct : Direct prm sp src f q s0 s rd)
    (only : ∀ t ∈ rowExprs s0.stmt, t = e) (through : scrutineeThrough? e = some p) :
    s = s0.stmt ∧ rd = RootTypes.scopeReads prm sp src f q := by
  rcases direct with h | ⟨t, mem, a, operand, moved⟩
  · exact h
  exfalso
  cases only t mem
  unfold scrutineeThrough? at through
  split at through
  · next amp p' hk =>
    unfold operandsOf at operand
    rw [hk] at operand
    cases List.mem_singleton.1 operand
    obtain ⟨_, _, _, _, kids⟩ := RootTypes.moved_shape moved
    cases kids
  · next p' hk =>
    unfold operandsOf at operand
    rw [hk] at operand
    cases List.mem_singleton.1 operand
    obtain ⟨_, _, _, _, kids⟩ := RootTypes.moved_shape moved
    cases kids
  · cases through

/-- The binders of a match's arms, its edges being those of phase 0 where one refers
to a fixed part or to a run: the scrutinee is then a place, which phase 1 never matches. -/
theorem arm_fit {rd : ActReads σ} (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
    (hs : stmtAt f.body q = some s0) (b : RootTypes.Back s0 m s) (direct : Direct prm sp src f q s0 s rd)
    (kind : (testKind? s).getD s.prod = "match_stmt") {A : List (Act σ)} {opt : Option (Matched σ)}
    {N : Nat → String → String}
    (gives : ∀ c p, (matched s).kids.find? (·.prod == "expr") = some c → scrutineeThrough? c = some p →
      (∀ k t, N k t = s!"{q}.{0} {s!"arm {k} {t}"}") ∧
      (Formed.Gives opt fun m => ∀ name variant field take, m.payload name variant field = some take →
        MakesPart (sourceFixes prm src sp f) take name) ∧
      ∀ b steps, rd = RootTypes.scopeReads prm sp src f q → PlaceFrom (sourceFixes prm src sp f) rd p b steps →
        InRun (sourceFixes prm src sp f) rd b steps →
          Formed.Gives opt fun m => ∀ name variant field take, m.payload name variant field = some take →
            TakesRun (sourceFixes prm src sp f) A take name) :
    ArmFit (sourceFixes prm src sp f) s q A opt N := by
  have kind := RootTypes.matched_kind kind
  have D := stmt_derived reads hf hs
  obtain ⟨plain, _, _, _, prod, kids, only⟩ := matched_back b (RootTypes.root_of D) kind
  have orig : (matched s0.stmt).prod = "match_stmt" ∨ (matched s0.stmt).prod = "value_match" := by
    rw [prod]
    exact kind
  intro k arm ha p hp
  obtain ⟨ha0, hp0, _⟩ := RootTypes.arm_back b plain kids ha hp
  have site : AtStmt f (binderName p.2 (q ++ [k])) q :=
    ⟨s0, p.2, hs, RootTypes.arm_binding orig ha0 hp0⟩
  have root := fun R => arm_no_root reads hf hs orig (R := R) site
  -- What the scrutinee of an arm that binds such a reference is, and the binder's version.
  have taken : ∀ {p0 : Tree} {payload : SPath},
      (RootTypes.FromLet s0.stmt q (binderName p.2 (q ++ [k])) p0 ∧ payload = [] ∨
        RootTypes.FromArm s0.stmt q (binderName p.2 (q ++ [k])) p0 payload) →
      payload ≠ [] ∧ (sourceFixes prm src sp f).version (binderName p.2 (q ++ [k])) (N k s!"version {p.2}") ∧
        rd = RootTypes.scopeReads prm sp src f q ∧
        ∃ c, (matched s).kids.find? (·.prod == "expr") = some c ∧ scrutineeThrough? c = some p0 := by
    intro p0 payload from_
    have from_ : RootTypes.FromArm s0.stmt q (binderName p.2 (q ++ [k])) p0 payload := by
      rcases from_ with ⟨⟨_, _, _, _, _, _, _, _, name, _⟩, _⟩ | arm
      · exact absurd (RootTypes.binder_position name) (by simp)
      · exact arm
    have version := from_
    obtain ⟨e0, _, _, _, _, _, expr0, through0, _, _, _, _, step⟩ := from_
    have expr0 : (matched s0.stmt).kids.find? (·.prod == "expr") = some e0 := expr0
    obtain ⟨same, scope⟩ := matched_direct direct (only _ expr0).2 through0
    have expr : (matched s).kids.find? (·.prod == "expr") = some e0 := by
      rw [same]
      exact expr0
    obtain ⟨names, _⟩ := gives e0 p0 expr through0
    refine ⟨by rw [step]; exact List.cons_ne_nil _ _, ?_, scope, e0, expr, through0⟩
    show Version f _ _
    exact .inr ⟨q, s0, site, hs, .inr ⟨k, p.2, p0, payload, version, rfl, names k _⟩⟩
  by_cases part : PartOf (prm.storage src) f (binderName p.2 (q ++ [k]))
  · obtain ⟨_, _, _, _, _, _, S, _⟩ := part_site reads hf part site hs
    obtain ⟨_, version, _, c, expr, through⟩ := taken S.from_
    exact .inr ⟨version, root, .inl ⟨part, (gives c _ expr through).2.1⟩⟩
  by_cases run : RunOf (prm.storage src) f (binderName p.2 (q ++ [k]))
  · obtain ⟨_, p0, payload, _, b', steps, S, on⟩ := run_site reads hf run site hs
    obtain ⟨some_, version, scope, c, expr, through⟩ := taken S.from_
    have none_ : formedDescriptor (prm.storage src) p0 payload = none := by
      unfold formedDescriptor
      exact ite_eq_right fun empty => some_ (List.isEmpty_iff.1 empty)
    have inside := (S.inside (sp := sp) reads hf on).resolve_left (by rw [none_]; exact Bool.false_ne_true)
    have names := S.names (sp := sp) reads hf none_
    rw [← scope] at inside names
    exact .inr ⟨version, root, .inr ⟨run, part, (gives c _ expr through).2.2 b' steps scope names inside⟩⟩
  · refine .inl fun whole => ?_
    rcases whole with ⟨R, point⟩ | is | is
    · exact root R point
    · exact part is
    · exact run is

theorem value_ok (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (formal : FormalRoots sp f)
    (q : SPos) (v : String) :
    MatchOK (sourceFixes prm src sp f) (Matched.value (σ := σ) (binderName "%scrutinee" q) v) :=
  ⟨.calm (machine_clear reads hf (x := "%scrutinee") (by decide) q) .nil,
    walks_one (local_leave reads hf formal _ _), fun _ h => by cases h⟩

theorem walks_pairs {before after : List (Act σ)} {pairs : List (Act σ × Act σ)}
    (w : Walks F before) (each : ∀ l ∈ pairs, Calm F l.1 ∧ Calm F l.2) (u : Walks F after) :
    Walks F (before ++ pairs.map (·.1) ++ after ++ pairs.map (·.2)) := by
  refine ((w.append (walks_all ?_)).append u).append (walks_all ?_)
  · intro a ha
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    exact (each l hl).1
  · intro a ha
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    exact (each l hl).2

theorem arm_walks {A : List (Act σ)} {opt : Option (Matched σ)} {N : Nat → String → String} (w : Walks F A)
    (safe : Formed.Gives opt (MatchOK F)) (fit : ArmFit F s q A opt N) {after : List (Act σ)} (u : Walks F after)
    (step : RootTypes.ArmNamed s q v opt N after as) : Walks F (A ++ as) := by
  obtain ⟨a, k, pats, n, ha, rfl | ⟨x, _, _, takes, hx, _, rfl, all⟩⟩ := step
  · exact w.append (.calm trivial u)
  have ok := safe x hx
  -- The acts before the first binding of a payload.
  have before : Walks F (A ++ .arm v pats k n :: (x.hold ++ takes.map (·.1) ++ after)) := by
    refine w.append (.calm trivial ((ok.hold.append (walks_all fun d hd => ?_)).append u))
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hd
    obtain ⟨b, _, name, take, pay, rfl⟩ := all l hl
    exact ok.payload name _ b.1 take pay
  have bound := before.binds (ds := takes.map (·.2)) fun d hd => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hd
    obtain ⟨b, hb, name, take, pay, rfl⟩ := all l hl
    have inside : take ∈ takes.map (·.1) := List.mem_map.2 ⟨_, hl, rfl⟩
    rcases fit k a ha b hb with clear | ⟨version, apart, ⟨part, makes⟩ | ⟨run, off, makes⟩⟩
    · exact .inl clear
    · exact .inr (.inl ⟨_, _, _, _, rfl, part, version, apart, take, by simp only [List.mem_append, List.mem_cons, inside,
        true_or, or_true], makes x hx _ _ _ _ pay⟩)
    · obtain ⟨ref, path, ty, rfl, plain, made⟩ := makes x hx _ _ _ _ pay
      refine .inr (.inr ⟨_, _, _, _, rfl, run, version, apart, off, ?_⟩)
      obtain ⟨xs, ys, eq⟩ := List.append_of_mem inside
      rw [eq, show A ++ Act.arm v pats k n :: (x.hold ++ (xs ++ Act.refPart name ref path ty :: ys) ++ after) =
        A ++ (Act.arm v pats k n :: (x.hold ++ xs)) ++ [Act.refPart name ref path ty] ++ (ys ++ after) by simp]
      exact (RunMade.part (made.later _) plain).later _
  have whole := bound.append ok.drop
  simpa only [List.append_assoc, List.cons_append] using whole

theorem arm_locals {est : List String} (h : est = [] ∨ ∃ k, est = (boundIn s k (q ++ [k])).map (·.2)) :
    Locals est := by
  rcases h with rfl | ⟨k, rfl⟩
  · exact fun _ h => by cases h
  · exact bound_locals _ _ _

theorem Walks.calm_of_not_declare (h : Walks F as) {act : Act σ} (mem : act ∈ as)
    (other : ∀ x r v ver, act ≠ .declare x r v ver) : Calm F act := by
  rcases h.kinds _ mem with c | ⟨x, r, v, ver, eq⟩
  · exact c
  · exact absurd eq (other x r v ver)

theorem Walks.writes (h : Walks F as) {r path what ver} (mem : .write r path what ver ∈ as) :
    Calm F (Act.write (σ := σ) r path what ver) := by
  exact h.calm_of_not_declare mem fun _ _ _ _ eq => by cases eq

theorem Walks.after (h : Walks F as) :
    Walks F ((as.drop (as.length - 1)).filter fun | .write .. => true | _ => false) := by
  apply walks_all
  intro a ha
  obtain ⟨mem, yes⟩ := List.mem_filter.1 ha
  cases a <;> cases yes
  exact h.writes (List.mem_of_mem_drop mem)

end Kernel.DescribeProof.KnownReferents
