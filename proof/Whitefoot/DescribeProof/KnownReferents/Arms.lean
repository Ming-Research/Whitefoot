module

public import Whitefoot.DescribeProof.KnownReferents.Dispatch
public import Whitefoot.DescribeProof.KnownReferents.Parts
public import Whitefoot.DescribeProof.KnownReferents.Results
public import Whitefoot.DescribeProof.KnownReferents.Scopes

/-!
# A match keeps fixed references (part L8, #2193)

An arm binds payloads, never a whole referent. On a consuming match
the final write waits until after the payloads have been read.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (matched matched_back stmt_derived)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove}
  {s s0 : Tree} {F : Fixes} {v : String} {as : List (Act σ)}

def ArmClear (F : Fixes) (s : Tree) (pos : SPos) : Prop :=
  ∀ k arm, (armsOf s)[k]? = some arm → ∀ p ∈ armBinders arm, ¬F.Whole (binderName p.2 (pos ++ [k]))

theorem arm_clear (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
    (hs : stmtAt f.body q = some s0) (b : RootTypes.Back s0 m s)
    (kind : (testKind? s).getD s.prod = "match_stmt") : ArmClear (sourceFixes sp f) s q := by
  have kind := RootTypes.matched_kind kind
  have D := stmt_derived reads hf hs
  obtain ⟨plain, _, _, _, prod, kids, _⟩ := matched_back b (RootTypes.root_of D) kind
  have orig : (matched s0.stmt).prod = "match_stmt" ∨ (matched s0.stmt).prod = "value_match" := by
    rw [prod]
    exact kind
  rintro k arm ha p hp ⟨_, point⟩
  obtain ⟨ha0, hp0, _⟩ := RootTypes.arm_back b plain kids ha hp
  have site : AtStmt f (binderName p.2 (q ++ [k])) q :=
    ⟨s0, p.2, hs, RootTypes.arm_binding orig ha0 hp0⟩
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

theorem value_ok (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (formal : FormalRoots sp f)
    (q : SPos) (v : String) :
    MatchOK (sourceFixes sp f) (Matched.value (σ := σ) (binderName "%scrutinee" q) v) :=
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

theorem arm_walks {opt : Option (Matched σ)} (safe : Formed.Gives opt (MatchOK F))
    (clear : ArmClear F s q) {after : List (Act σ)} (u : Walks F after) (step : RootTypes.ArmStep s q v opt after as) : Walks F as := by
  obtain ⟨a, k, _, _, ha, rfl | ⟨x, _, _, takes, hx, _, rfl, all⟩⟩ := step
  · exact .calm trivial u
  have ok := safe x hx
  refine .calm trivial ((walks_pairs ok.hold ?_ u).append ok.drop)
  intro l hl
  obtain ⟨b, hb, name, take, _, pay, rfl⟩ := all l hl
  exact ⟨ok.payload name _ b.1 take pay, clear k a ha b hb⟩

theorem arm_locals {est : List String} (h : est = [] ∨ ∃ k, est = (boundIn s k (q ++ [k])).map (·.2)) :
    Locals est := by
  rcases h with rfl | ⟨k, rfl⟩
  · exact fun _ h => by cases h
  · exact bound_locals _ _ _

theorem Walks.take (h : Walks F as) (n : Nat) : Walks F (as.take n) := by
  induction h generalizing n with
  | nil => rw [List.take_nil]; exact .nil
  | calm c _ ih =>
    cases n with
    | zero => exact .nil
    | succ n => exact .calm c (ih n)
  | pair c p _ ih =>
    cases n with
    | zero => exact .nil
    | succ n =>
      cases n with
      | zero => exact walks_one c
      | succ n => exact .pair c p (ih n)

theorem Walks.calm_of_not_declare (h : Walks F as) {act : Act σ} (mem : act ∈ as)
    (other : ∀ x r v ver, act ≠ .declare x r v ver) : Calm F act := by
  induction h with
  | nil => cases mem
  | calm c _ ih =>
    rcases List.mem_cons.1 mem with eq | mem
    · exact eq.symm ▸ c
    · exact ih mem
  | pair c p _ ih =>
    rcases List.mem_cons.1 mem with eq | mem
    · exact eq.symm ▸ c
    · obtain ⟨_, _, _, _, rfl, _⟩ := p
      rcases List.mem_cons.1 mem with eq | mem
      · exact absurd eq (other _ _ _ _)
      · exact ih mem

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
