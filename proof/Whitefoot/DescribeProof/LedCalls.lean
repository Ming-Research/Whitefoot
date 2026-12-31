module

public import Whitefoot.DescribeProof.LedExpressions

/-!
# Path sources at calls and moves (#2191)

The target of an update is evaluated with the first argument. The second
transfer contains only its write. If it writes a root directly the root
is local, since a place reached through a parameter retains its reference.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof.Formed (Gives gives_none gives_some gives_mapM)
open DescribeProof

variable {σ : StateSetting} {f : SourceFn} {rd : ActReads σ} {fuel : Nat}
  {name result site ver : String} {nm : String → String} {as : List (Act σ)}
  {dc : DeclaredCall σ} {info : CallInfo σ}

theorem call_sources (s : EvaluationSources f rd)
    (made : callInfoOf rd fuel dc nm result site = some (as, info)) : PathSources f as :=
  info_sources (evaluated s fuel).atom made

theorem start_sources {caller : String} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {e : Tree}
    (s : EvaluationSources f rd)
    (h : startCall prm sp src caller rd fuel e nm result site = some (as, info)) : PathSources f as := by
  unfold startCall at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨_, _⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, h⟩ := RootTypes.guarded h
  cases h
  exact call_sources s made

theorem local_target (s : EvaluationSources f rd) {p : Tree} {q : PlaceAt} {root : String}
    (got : placeActs rd name fuel p = some (as, q)) (direct : q.root = some root)
    (own : q.through = none) : ∀ y, root ≠ referentName y := by
  cases fuel with
  | zero => unfold placeActs at got; cases got
  | succ fuel =>
    unfold placeActs at got
    split at got
    · next x steps _ =>
      obtain ⟨r, named, got⟩ := Option.bind_eq_some_iff.1 got
      dsimp only at got
      split at got
      · obtain ⟨⟨_, _⟩, _, got⟩ := Option.bind_eq_some_iff.1 got
        obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.1 got
        obtain ⟨⟨_, _⟩, _, got⟩ := Option.bind_eq_some_iff.1 got
        obtain ⟨⟨_, _⟩, _, got⟩ := Option.bind_eq_some_iff.1 got
        cases got
        cases direct
      · cases steps with
        | nil =>
          cases got
          cases direct
          exact s.names _ _ named
        | cons step rest =>
          dsimp only at got
          split at got
          · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 got
            cases eq
            cases own
          · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 got
            cases eq
            cases direct
            exact s.names _ _ named
    · cases got

theorem update_sources (s : EvaluationSources f rd) {param : String} {place : Tree} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (as, info, put)) :
    PathSources f as ∧ PathSources f [put] := by
  unfold updateActs at h
  dsimp only at h
  obtain ⟨⟨acts, q⟩, got, h⟩ := Option.bind_eq_some_iff.1 h
  have ev := evaluated s fuel
  have given : ∀ {take : Act σ} (old : String), UsesPath f acts take → ∀ n a,
      Gives (if n == old then some (acts ++ [take], old) else atomActs rd n fuel a)
        fun x => PathSources f x.1 := by
    intro take old used n a
    split
    · exact gives_some ((ev.place _ _ _ got).1.snoc used)
    · exact ev.atom _ _
  dsimp only at h
  split at h
  all_goals
    obtain ⟨⟨take, write⟩, which, h⟩ := Option.bind_eq_some_iff.1 h
    cases which
  all_goals
    obtain ⟨⟨before, call⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine ⟨info_sources ?_ made, ?_⟩
    · apply given
      intro _ _ eq
      cases eq <;> exact s.direct got (by assumption)
    · intro x mem root path hit y _ eq
      cases List.mem_singleton.1 mem
      cases hit <;> exact False.elim (local_target s got (by assumption) (by assumption) y eq)

theorem sources_flatten {xs : List (List (Act σ))} (each : ∀ x ∈ xs, PathSources f x) :
    PathSources f xs.flatten := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact (each a List.mem_cons_self).append (ih fun x h => each x (List.mem_cons_of_mem _ h))

theorem PathSources.all_short (short : ∀ x ∈ as, ∀ r path, x.place? = some ⟨.root r, path⟩ → path = []) :
    PathSources f as := by
  intro x mem root path place _ _ _
  obtain rfl := short x mem root path place
  exact ⟨fun ne => absurd rfl ne, by simp [SPath.subscripts]⟩

theorem move_sources (s : EvaluationSources f rd) {m : PartMove} {pos : SPos}
    (got : partMoveActs rd fuel pos m nm = some as) : PathSources f as := by
  unfold partMoveActs at got
  obtain ⟨holds, made, got⟩ := Option.bind_eq_some_iff.1 got
  have each : ∀ l ∈ holds, PathSources f l := by
    refine gives_mapM _ (fun ⟨x, a⟩ _ l h => ?_) holds made
    dsimp only at h
    obtain ⟨_, h⟩ := RootTypes.guarded h
    obtain ⟨⟨_, _⟩, atom, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ((evaluated s fuel).atom _ _ _ atom).snoc (by intro _ _ eq; cases eq)
  cases got
  refine (sources_flatten each).append (.all_short ?_)
  intro x mem r path hit
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
  cases hit
  rfl

end Kernel.LedAlike
