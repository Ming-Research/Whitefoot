import Whitefoot.DescribeProof.HeldReferences.Proved
import Whitefoot.ReferentVersions

/-! # Occupancy at a write through a held or temporary reference (#2263) -/

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

theorem through_filled {σ : StateSetting} (laws : StateLaws σ) {S : State σ}
    (wf : S.WellFormed = true) {ref ver : String} {path : SPath} {wk : WriteKind}
    (formed : (Act.through ref path wk ver).formedIn S = true)
    (coded : Coded S (.through ref path wk ver)) {v : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a v) (point : AtPoint True S v a)
    (taken : ActTaken σ S v a b (.through ref path wk ver)) : ThroughFilled S v a ref path wk := by
  intro t p c under gives
  obtain ⟨_, _, y, _, _, _, valid, _, gave, _, _, _, _, _, _, resolves, leaves⟩ := taken
  have known : S.placesKnown ref = true := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.2
  obtain ⟨_, al⟩ := point.1
  obtain ⟨g, tr, ty, content, typed, refers, sel⟩ := through_parts under
  have value := used_there laws wf cover al (point.2 trivial) valid resolves known content typed refers
  obtain ⟨_, _, _, tq, _, _, pathed, x, hx, ok⟩ := OwnWriteTyped.selected_led laws sel value
  refine ⟨?_, by rw [hx]; rfl⟩
  have plain : σ.referent tq = none := by
    cases hr : σ.referent tq with
    | none => rfl
    | some u =>
      have no := laws.referent_no_value tq u x hr
      rw [typed_of_typedHeld ok] at no
      cases no
  obtain ⟨z, eq, same⟩ : ∃ z, c = some z ∧ y = some z := by
    cases wk with
    | value k =>
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 gives.2
      exact ⟨z, hz, gave.1.trans (gives.1.symm.trans hz)⟩
    | effect => exact absurd rfl coded.1
    | consumed => exact absurd rfl coded.2
  obtain ⟨_, type, holds⟩ := leaves z same
  rw [typed, Option.bind_some, refers, Option.bind_some] at type
  obtain rfl := Option.some.inj (type.symm.trans ((ValueActs.pathTy_canonical S.canon path ty).symm.trans pathed))
  cases z with
  | owned w => exact ⟨w, eq⟩
  | _ =>
    have refTy : (σ.referent tq).isSome = true := (Bool.and_eq_true_iff.1 holds).2
    rw [plain] at refTy
    cases refTy

/-- Fresh keys supplied to the write cannot change the contents already
read by the prefix. Recover coverage before applying the prefix theorem. -/
theorem prefix_filled {R : Reader} {src : SourceProgram} (know : FormalsApart.RunsKnown R src)
    (accepts : R.Accepts src) (plain : R.NoLengthReferences src)
    {p : SPt} {S : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
    {inputs out : SValuation → Prop} {pre post : List (Act (R.setting src))}
    {ref ver : String} {path : SPath} {wk : WriteKind}
    (mem : (p, some S, pre ++ .through ref path wk ver :: post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true)
    (start : ∀ v, inputs v → CoversUnder (R.setting src) S a v → AtPoint True S v a)
    (taken : ActsTaken (R.setting src) S pre a b inputs out)
    {x : SValuation} {batch : List (String × Option Held)} (hx : out x)
    (fresh : ∀ n ∈ (S.applyAll pre).nodes, batch.lookup n.name = none)
    (cover : CoversUnder (R.setting src) (S.applyAll pre) b (x.supply batch))
    {c : ArrivalAt (R.setting src)}
    (one : ActTaken (R.setting src) (S.applyAll pre) (x.supply batch) b c (.through ref path wk ver)) :
    ThroughFilled (S.applyAll pre) (x.supply batch) b ref path wk := by
  obtain ⟨_, kept, _⟩ := transfer_kept know accepts plain mem
  obtain ⟨before, formed, coded, _⟩ := actsKept_append kept
  have well := kept_wf know.laws wf before
  have old : CoversUnder (R.setting src) (S.applyAll pre) b x := by
    obtain ⟨took, place, choice, roots, facts⟩ := cover
    have eq := evalAll_supply x _ batch fresh
    refine ⟨took, place, choice, ?_, ?_⟩
    · rw [eq] at roots
      exact roots
    · intro fact hm ha
      have holds := facts fact hm ha
      rw [eq] at holds
      exact holds
  obtain ⟨_, _, _, here⟩ := prefix_points know accepts plain (fun _ => typed_steps know accepts) mem wf taken start
  have point := here x hx old
  obtain ⟨⟨A, al, _⟩, was⟩ := typed_supply well old point.lasts
    ⟨point.2 trivial, fun _ mem => nomatch mem⟩ fresh
  exact through_filled know.laws well formed coded cover ⟨⟨A, al⟩, fun _ => was.1⟩ one

end Kernel.DescribeProof.HeldReferences
