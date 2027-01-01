module

public import Whitefoot.DescribeProof.LedEvaluation

/-!
# Paths of expression operands and assignments (#2191)

An exchange evaluates both paths before either read. Each use of a
path can therefore find its offsets in the same pair of evaluations.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof.Formed (Gives gives_none gives_some gives_any gives_bind gives_mapM)

variable {σ : StateSetting} {f : SourceFn} {rd : ActReads σ} {fuel : Nat}
  {prm : RowParams} {src : Source} {sp : SourceStateParams σ}
  {name v : String} {p : Tree} {as : List (Act σ)} {q : PlaceAt}

theorem sources_flat {α : Type} {g : α → List (Act σ)} {xs : List α}
    (each : ∀ x ∈ xs, PathSources f (g x)) : PathSources f (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact (each a List.mem_cons_self).append (ih fun x h => each x (List.mem_cons_of_mem _ h))

def UsesPath (f : SourceFn) (as : List (Act σ)) (act : Act σ) : Prop :=
  ∀ r path, act.place? = some ⟨.root r, path⟩ → FromPath f as r path

theorem reading_source (s : EvaluationSources f rd) (made : placeActs rd name fuel p = some (as, q))
    (x : String) : Gives (q.reading x) (UsesPath f as) := by
  intro act h
  unfold PlaceAt.reading at h
  split at h
  · next r hr =>
    cases h
    intro _ _ eq; cases eq
    exact s.direct made hr
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    intro _ _ eq; cases eq

theorem writing_source (s : EvaluationSources f rd) (made : placeActs rd name fuel p = some (as, q))
    (x ver : String) : Gives (q.writing x ver) (UsesPath f as) := by
  intro act h
  unfold PlaceAt.writing at h
  split at h
  · cases h
    intro _ _ eq; cases eq
  · obtain ⟨_, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    intro _ _ eq; cases eq
    exact s.direct made hr

theorem target_sources (s : EvaluationSources f rd) (h : targetActs rd fuel name v p = some as) :
    PathSources f as := by
  unfold targetActs at h
  obtain ⟨⟨_, _⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, write, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  exact ((evaluated s fuel).place _ _ _ made).1.snoc (writing_source s made _ _ _ write)

theorem exchange_sources (s : EvaluationSources f rd) {other : Tree}
    (h : exchangeActs rd fuel name p other = some (as, v)) : PathSources f as := by
  unfold exchangeActs at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨left, _⟩, one, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨right, _⟩, two, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ty, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a, ra, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, rb, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, wc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, wd, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have ev := evaluated s fuel
  have first := (ev.place _ _ _ one).1.append (ev.place _ _ _ two).1
  have last : ∀ x ∈ [a, b, c, d, Act.lit name .unit ty], UsesPath f (left ++ right) x := by
    intro x mem r path hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact (reading_source s one _ _ ra r path hit).extend fun _ m => List.mem_append_left _ m
    · exact (reading_source s two _ _ rb r path hit).extend fun _ m => List.mem_append_right _ m
    · exact (writing_source s one _ _ _ wc r path hit).extend fun _ m => List.mem_append_left _ m
    · exact (writing_source s two _ _ _ wd r path hit).extend fun _ m => List.mem_append_right _ m
    · cases hit
  intro x mem r path hit y param eq
  have prior : (path ≠ [] ∨ x.writes = false → ∃ z, DescribeProof.KnownReferents.Points f z r) ∧
      ∀ i ∈ path.subscripts, Supplied (left ++ right) i ∧ OffsetName i := by
    rcases List.mem_append.1 mem with old | new
    · exact first x old r path hit y param eq
    obtain ⟨root, offsets⟩ := last x new r path hit
    exact ⟨fun _ => root y param eq, offsets⟩
  exact ⟨prior.1, fun i hi => ⟨(prior.2 i hi).1.left _, (prior.2 i hi).2⟩⟩

theorem operand_sources (s : EvaluationSources f rd) (args : List Tree) (N : Nat → String) :
    Gives (args.zipIdx.mapM fun (a, i) => atomActs rd (N i) fuel a) fun ps => ∀ x ∈ ps, PathSources f x.1 :=
  gives_mapM _ fun ⟨a, i⟩ _ => (evaluated s fuel).atom (N i) a

theorem expr_sources (s : EvaluationSources f rd) {truth : σ.Ty} {e : Tree}
    (h : exprActs prm sp src rd truth fuel name e = some (as, v)) : PathSources f as := by
  have ev := evaluated s fuel
  let N := fun i : Nat => s!"{name} operand {i}"
  suffices Gives (exprActs prm sp src rd truth fuel name e) fun x => PathSources f x.1 from this _ h
  unfold exprActs
  dsimp only
  split
  · refine gives_bind (ev.atom _ _) fun ⟨_, _⟩ ha => ?_
    refine gives_bind (ev.atom _ _) fun ⟨_, _⟩ hb => ?_
    exact gives_bind (gives_any _) fun _ _ => gives_some ((ha.append hb).snoc (by intro _ _ eq; cases eq))
  · exact ev.atom _ _
  · exact gives_bind (operand_sources s _ N) fun _ all =>
      gives_some ((sources_flat all).snoc (by intro _ _ eq; cases eq))
  · split
    · split
      · exact gives_none
      · refine gives_bind (operand_sources s _ N) fun _ all => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some ((sources_flat all).snoc (by intro _ _ eq; cases eq))
    · rintro ⟨_, _⟩ got
      obtain ⟨⟨_, _⟩, _, got⟩ := Option.bind_eq_some_iff.1 got
      exact exchange_sources s got
    · exact gives_bind (gives_any _) fun _ _ => gives_some (.short (by intro _ _ eq; cases eq))
    · refine gives_bind (operand_sources s _ N) fun _ all => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some ((sources_flat all).snoc (by intro _ _ eq; cases eq))
    · exact gives_none
  · exact gives_none

theorem info_sources {dc : DeclaredCall σ} {nm : String → String} {result site : String} {info : CallInfo σ}
    {value : String → Tree → Option (List (Act σ) × String)}
    (each : ∀ name a, Gives (value name a) fun x => PathSources f x.1)
    (h : callInfoBy value dc nm result site = some (as, info)) : PathSources f as := by
  unfold callInfoBy at h
  obtain ⟨parts, made, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  have all := gives_mapM (P := fun y : String × List (Act σ) × String × Bool => PathSources f y.2.1) dc.args
    (fun _ _ => gives_bind (gives_any _) fun _ _ =>
      gives_bind (each _ _) fun _ h' => gives_some h') parts made
  exact sources_flat all

end Kernel.LedAlike
