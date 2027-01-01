module

public import Whitefoot.DescribeProof.HeldReferences.NumberPart
public import Whitefoot.DescribeProof.HeldReferences.NumberLocal
public import Whitefoot.DescribeProof.HeldReferences.NumberThrough

/-! # Each structural act preserves both kinds of target -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs ReferencesSelect ClauseReads

variable {σ : StateSetting} {S : State σ} {u w : SValuation} {a b : ArrivalAt σ}
  {A : Place → σ.Ty → Prop} {name ref : String} {t : σ.Ty} {path : SPath}

theorem number_part (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : (Act.refPart name ref path t : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b (.refPart name ref path t))
    (output : ActOutput S (.refPart name ref path t) u w)
    (after : CoversUnder σ (S.perform (.refPart name ref path t)) b w)
    (track : TracksEither S u a.store A (S.canon ref)) :
    let T := S.perform (.refPart name ref path t)
    NumberFollows T w b.store (Reached σ b.store A) (T.canon name) ∧
      (TypedName S u a.store (S.canon ref) → TypedName T w b.store (T.canon name)) := by
  have scalar : (let T := S.perform (.refPart name ref path t)
      TracksNumber T u b.store A (T.canon name)) → _ := fun tr =>
    let res := number_part_output laws wf formed cover taken output after tr
    And.intro (And.intro res.1.1 (res.1.2.reached laws))
      (fun _ : TypedName S u a.store (S.canon ref) => res.2)
  have own : (let T := S.perform (.refPart name ref path t)
      (∃ h, contentIn (evalAll σ u T) (T.canon name) = some h) ∧ TracksLocal σ T u b.store A (T.canon name)) → _ :=
    fun made =>
      let res := number_part_local laws wf formed cover taken output after made
      And.intro (And.intro res.1.1 (res.1.2.reached laws)) (fun _ : TypedName S u a.store (S.canon ref) => res.2)
  rcases track with ⟨ordinary, runs⟩ | number | here
  · rcases number_fallback laws wf formed cover taken output after ordinary runs with ⟨was, typed⟩ | tr | made
    · rw [taken.1]
      refine ⟨⟨was.1, .inl ⟨was.2, ?_⟩⟩, typed⟩
      have parts := formed
      simp only [Act.formedIn, Bool.and_eq_true] at parts
      obtain ⟨⟨⟨⟨⟨fresh, read⟩, sub⟩, _⟩, _⟩, _⟩ := parts
      let ts := (S.targetsOf S.nodes.length ref).filterMap (S.partTarget (S.canon ref) (path.canonical S.canon))
      have node : (⟨name, .val (.ref ts), t⟩ : SNode σ) ∈ (S.perform (.refPart name ref path t)).nodes := by
        change _ ∈ (S.addValue name (.ref ts) t).nodes
        rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
        exact List.mem_cons_self
      refine made_runs laws wf formed rfl cover taken output after node
        (partTarget_ok (wellFormed_iff.mp wf) read sub) was ?_
      intro tg mem _ run
      obtain ⟨x, _, part⟩ := List.mem_filterMap.mp mem
      unfold State.partTarget at part
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp part
      cases cap : x.capture <;> rw [cap] at run <;> cases run
    · exact scalar tr
    · exact own made
  · exact scalar (taken_alias_tracks laws wf cover formed taken number)
  · exact own (taken_alias_local laws wf cover formed taken here)

theorem number_part_act (laws : StateLaws σ) : NumberAct S (.refPart name ref path t) := by
  intro made wf formed coded kept u w a b A cover al tracked there taken output after
  have old := numbers_divided laws wf kept cover al tracked (ref := ref) List.mem_cons_self
    (fun held => referenceValid_held taken.2.2.1 held)
  refine ⟨_, number_quiet laws wf formed rfl cover al taken output after, fun y eq => ?_⟩
  obtain rfl : name = y := Option.some.inj eq
  exact (number_part laws wf formed cover taken output after old).1

theorem number_act (laws : StateLaws σ) (act : Act σ) : NumberAct S act := by
  cases act with
  | write => exact number_write laws
  | through => exact number_through laws
  | declare => exact number_declare laws
  | atomic => exact number_atomic laws
  | leave => exact number_leave laws
  | constant => intro _ _ _ coded; exact coded.elim
  | entries => exact number_entries laws
  | read => exact number_read laws
  | form => exact number_form laws
  | refPart => exact number_part_act laws
  | slice => exact number_slice_act laws
  | formRange => exact number_range laws
  | _ =>
    intro made wf formed coded kept u w a b A cover al tracked there taken output after
    exact ⟨_, number_quiet laws wf formed rfl cover al taken output after, fun _ eq => nomatch eq⟩

end Kernel.DescribeProof.HeldReferences
