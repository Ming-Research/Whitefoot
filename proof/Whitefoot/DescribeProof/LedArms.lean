module

public import Whitefoot.DescribeProof.RootTypes.Edges
public import Whitefoot.DescribeProof.RootTypes.Fuel
public import Whitefoot.DescribeProof.LedExpressions

/-!
# Sources of the payload steps of a match (#2191)

The arm can insert reads before the final consumption of the scrutinee.
All actions of the original evaluation remain on this transfer. Payload
steps use the scrutinee's offsets and introduce none of their own.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof DescribeProof.KnownReferents

variable {σ : StateSetting} {f : SourceFn} {as bs pre after steps : List (Act σ)}
  {m : Kernel.Matched σ} {opt : Option (Kernel.Matched σ)} {pos : SPos} {v : String} {s : Tree}

theorem PathSources.insert (old : PathSources f as) (kept : ∀ a ∈ as, a ∈ bs)
    (extra : ∀ a ∈ bs, a ∈ as ∨ UsesPath f as a) : PathSources f bs := by
  intro a mem r path place y param eq
  have src : (path ≠ [] ∨ a.writes = false → ∃ x, Points f x r) ∧
      ∀ i ∈ path.subscripts, Supplied as i ∧ OffsetName i := by
    rcases extra a mem with h | h
    · exact old a h r path place y param eq
    obtain ⟨root, offsets⟩ := h r path place
    exact ⟨fun _ => root y param eq, offsets⟩
  refine ⟨src.1, fun i hi => ?_⟩
  obtain ⟨⟨a, ha, out⟩, name⟩ := src.2 i hi
  exact ⟨⟨a, kept a ha, out⟩, name⟩

structure MatchSources (f : SourceFn) (as : List (Act σ)) (m : Kernel.Matched σ) : Prop where
  root : ∀ r, m.root = some r → FromPath f as r m.path
  hold : ∀ a ∈ m.hold, UsesPath f as a
  drop : ∀ a ∈ m.drop, UsesPath f as a

theorem value_sources (x : String) (p : SPos) (name : String) :
    MatchSources f as (.value (binderName x p) name) := by
  constructor
  · intro r eq
    cases eq
    exact ⟨fun y _ e => absurd e (RootTypes.binder_no_referent x y p), by simp [SPath.subscripts, Kernel.Matched.value]⟩
  all_goals
    intro a mem
    cases List.mem_singleton.1 mem
    intro _ _ h
    cases h

theorem MatchSources.payload (src : MatchSources f as m) {name tag field : String} {a : Act σ}
    (made : m.payload name tag field = some a) : UsesPath f as a := by
  have path : ∀ r, m.root = some r → FromPath f as r (m.path ++ [.payload tag field]) := by
    intro r eq
    obtain ⟨direct, subs⟩ := src.root r eq
    exact ⟨direct, by simpa [SPath.subscripts] using subs⟩
  unfold Kernel.Matched.payload at made
  split at made
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 made
    intro _ _ h
    cases h
    exact path r hr
  · next ref root _ eq =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
    intro _ _ h
    cases h
    exact path root eq
  · split at made
    · cases made
      intro _ _ h
      cases h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
      intro _ _ h
      cases h

theorem arm_sources (old : PathSources f (pre ++ after))
    (matched : ∀ m, opt = some m → MatchSources f (pre ++ after) m)
    (made : RootTypes.ArmStep s pos v opt after steps) : PathSources f (pre ++ steps) := by
  obtain ⟨_, _, _, _, _, rfl | ⟨m, _, _, takes, eq, _, rfl, each⟩⟩ := made
  · apply old.insert
    · intro a mem
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      exact mem.imp_right Or.inr
    · intro a mem
      simp only [List.mem_append, List.mem_cons] at mem
      rcases mem with h | rfl | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr (fun _ _ h => by cases h)
      · exact .inl (List.mem_append_right _ h)
  have src := matched m eq
  apply old.insert
  · intro a mem
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    exact mem.imp_right fun h => .inr (.inl (.inl (.inr h)))
  · intro a mem
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with h | rfl | (((h | h) | h) | h) | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inr (fun _ _ h => by cases h)
    · exact .inr (src.hold a h)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
      obtain ⟨_, _, _, _, _, got, rfl⟩ := each l hl
      exact .inr (src.payload got)
    · exact .inl (List.mem_append_right _ h)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
      obtain ⟨_, _, _, _, _, _, rfl⟩ := each l hl
      exact .inr (fun _ _ h => by cases h)
    · exact .inr (src.drop a h)

/-- The matched place uses the evaluation of the scrutinee, including
the case where a move consumes its root after the read. A measure cannot
supply a payload and is treated separately by the typing of the arm. -/
theorem matched_sources {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {rd : ActReads σ} {name : String} {fuel : Nat} {c : Tree}
    (source : EvaluationSources f rd)
    (made : exprActs prm sp src rd σ.truth fuel name (dispatchedExpr c) = some (as, v))
    (plain : ∀ p, (dispatchedExpr c).kids = [.node "atom" [p]] → (rd.measure p).isSome ≠ true)
    (unsaved : RootTypes.Unsaved (dispatchedExpr c))
    (selected : matchedOf rd sp.refOf fuel (binderName "%scrutinee" pos) v c = some m) :
    MatchSources f as m := by
  revert selected
  unfold matchedOf
  extract_lets byRef place
  intro selected
  have fromPlace : ∀ p, ((∃ w, (dispatchedExpr c).kids = [.node "atom" [.leaf w, p]]) ∨
      (dispatchedExpr c).kids = [.node "atom" [p]] ∧ p.prod = "place") →
      place p = some m → MatchSources f as m := by
    intro p shape h
    obtain ⟨same, how⟩ := RootTypes.scrutinee_acts made
      (shape.imp_left fun ⟨w, kids⟩ => ⟨w, unsaved w p kids, kids⟩)
    rcases how with ⟨xs, q, _, hp, _, rest⟩ | ⟨one, measured⟩
    · have sub : ∀ a ∈ xs, a ∈ as := by
        intro a mem
        rcases rest with ⟨_, eq⟩ | ⟨_, _, eq⟩ <;> rw [eq] <;> exact List.mem_append_left _ mem
      have direct : ∀ r, q.root = some r → FromPath f as r q.path :=
        fun _ root => (source.direct hp root).extend sub
      have hp' : placeActs rd v fuel p = some (xs, q) := by rw [same]; exact hp
      simp only [place, hp', Option.bind_some] at h
      split at h
      · next root eq _ =>
        cases h
        exact ⟨fun _ he => direct _ (eq.trans he), (fun _ he => nomatch he), fun _ he => nomatch he⟩
      · cases h
        exact ⟨direct, (fun _ he => nomatch he), fun _ he => nomatch he⟩
      · cases h
    · exact absurd measured (plain p one)
  split at selected
  · next w p hk => exact fromPlace p (.inl ⟨w, hk⟩) selected
  · next p hk =>
    split at selected
    · next is => exact fromPlace p (.inr ⟨hk, eq_of_beq is⟩) selected
    · cases selected
      exact value_sources _ _ _
  · cases selected
    exact value_sources _ _ _

theorem evaluated_arm_sources {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {rd : ActReads σ} {name : String} {fuel : Nat} {c : Tree}
    (source : EvaluationSources f rd)
    (made : exprActs prm sp src rd σ.truth fuel name (dispatchedExpr c) = some (as, v))
    {P : Prop} {B : String → Option σ.Ty} (laws : StateLaws σ)
    (types : RootTypes.RowTypes prm sp src f pos P rd B s) (now : P)
    (kind : (testKind? s).getD s.prod = "match_stmt")
    (found : (RootTypes.matched s).kids.find? (·.prod == "expr") = some c)
    (last : after = (as.drop (as.length - 1)).filter RootTypes.writesRoot)
    (arm : RootTypes.ArmStep s pos v (matchedOf rd sp.refOf fuel (binderName "%scrutinee" pos) v c) after steps) :
    PathSources f (as.take (as.length - after.length) ++ steps) := by
  have whole : as.take (as.length - after.length) ++ after = as := by
    rcases RootTypes.cut_last as after last with ⟨e, t⟩ | ⟨_, _, e, _, e', t⟩
    · rw [t, e, List.append_nil]
    · rw [t, e', ← e]
  by_cases bound : ∃ (k : Nat) (a : Tree) (b : String × String), (armsOf s)[k]? = some a ∧ b ∈ armBinders a
  · obtain ⟨k, a, b, hk, hb⟩ := bound
    obtain ⟨ty, u, ev, path, _⟩ := types.arms kind c found k a hk b hb
    have plain : ∀ p, (dispatchedExpr c).kids = [.node "atom" [p]] → (rd.measure p).isSome ≠ true := by
      intro p one measured
      have int := RootTypes.scrutinee_measured (ev.typed now) one measured
      cases int.symm.trans ev.reads
      obtain ⟨y, hy, _⟩ := Option.bind_eq_some_iff.1 path
      rw [laws.int_no_payload] at hy
      cases hy
    refine arm_sources ?_ ?_ arm
    · rw [whole]
      exact expr_sources source made
    · intro m h
      rw [whole]
      exact matched_sources source made plain
        (RootTypes.unsaved_dispatched (types.unsaved kind c found)) h
  have old : PathSources f (as.take (as.length - after.length) ++ after) := by
    rw [whole]
    exact expr_sources source made
  obtain ⟨a, k, pats, n, hk, eq | ⟨m, t, rest, takes, from_, kids, eq, each⟩⟩ := arm
  · exact arm_sources (opt := none) old (fun _ h => nomatch h)
      (s := s) (pos := pos) (v := v) ⟨a, k, pats, n, hk, .inl eq⟩
  have empty : takes = [] := by
    cases takes with
    | nil => rfl
    | cons x xs =>
      obtain ⟨b, hb, _⟩ := each x List.mem_cons_self
      exact (bound ⟨k, a, b, hk, hb⟩).elim
  rcases RootTypes.matched_from from_ with ⟨value, _⟩ | ⟨_, _, _, _, _, hold, drop, _⟩
  · subst m
    refine arm_sources (opt := some (.value (binderName "%scrutinee" pos) v)) old ?_
      (s := s) (pos := pos) (v := v) ⟨a, k, pats, n, hk, .inr ⟨_, t, rest, takes, rfl, kids, eq, each⟩⟩
    intro m h
    cases h
    exact value_sources _ _ _
  · simp only [hold, drop, empty, List.map_nil, List.nil_append, List.append_nil] at eq
    exact arm_sources (opt := none) old (fun _ h => nomatch h)
      (s := s) (pos := pos) (v := v) ⟨a, k, pats, n, hk, .inl eq⟩

end Kernel.LedAlike
