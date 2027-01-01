module

public import Whitefoot.DescribeProof.HeldReferences.Proved
public import Whitefoot.ReferentVersions

/-! # Occupancy at a write through a held or temporary reference (#2263) -/

@[expose] public section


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
  obtain ⟨dest, type, holds⟩ := leaves z same
  rw [typed, Option.bind_some, refers, Option.bind_some] at type
  have sameTy := Option.some.inj (type.symm.trans ((ValueActs.pathTy_canonical S.canon path ty).symm.trans pathed))
  subst dest
  cases z with
  | owned w => exact ⟨w, eq⟩
  | _ =>
    have refTy : (σ.referent tq).isSome = true := (Bool.and_eq_true_iff.1 holds).2
    rw [plain] at refTy
    cases refTy

/-- Fresh keys supplied to the write cannot change the contents already
read by the prefix. Recover coverage before applying the prefix theorem. -/
theorem prefix_filled {R : Reader} {src : SourceProgram} (know : FormalsApart.RunsKnown R src)
    (accepts : R.Accepts src) (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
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
  obtain ⟨_, kept, _⟩ := Ordinary.transfer_kept know accepts plain mem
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
  obtain ⟨_, _, _, here⟩ := Ordinary.prefix_points know accepts plain (fun _ => typed_steps know accepts) mem wf taken start
  have point := here x hx old
  obtain ⟨⟨A, al, _⟩, was⟩ := typed_supply well old point.lasts
    ⟨point.2 trivial, fun _ mem => nomatch mem⟩ fresh
  exact through_filled know.laws well formed coded cover ⟨⟨A, al⟩, fun _ => was.1⟩ one

end Kernel.DescribeProof.HeldReferences

namespace Kernel

open StateProof DescribeProof DescribeProof.HeldReferences

/-- Every prefix starts with live, typed references. A returned start
has a witness for the continuation, independent of the prefix and its
output valuation. Excluding length borrows and entry selections is required by the point and
prefix theorems of #2161. -/
theorem writtenReferentsThere_of (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (roots : SourceRootsTyped) (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect)
    (refs : ReferentsTyped) :
    EveryDescribed fun R src env start m prior =>
      R.NoLengthReferences src → R.NoEntrySelections src → ThroughWritesFilled R src env start m prior := by
  intro R w permits src env start received h free m prior so lengths entries
  have plain := And.intro lengths entries
  have know := FormalsApart.runsKnown covered formed h.static
  have keeps := ways R w permits src env start received h free m prior so
  have types : True → TypesStep R src := fun _ => typed_steps know h.accepts
  have validity := returning_validity h covered formed free so.execution
  have sources := arguments_held h covered formed free so.execution
  have returns := Ordinary.return_points h covered formed free so.execution (.of_ways keeps) sources plain types validity
  intro p S a inputs origin pre ref path wk ver post mem
  have initial : S.WellFormed = true ∧
      ∀ v, inputs v → CoversUnder (R.setting src) S a v → AtPoint True S v a := by
    cases origin with
    | standing s act state stands =>
      exact ⟨know.states _ _ state, Ordinary.standing_points h covered free so know keeps plain types returns stands _ state⟩
    | inPlace s f edge =>
      obtain ⟨wf, _, _, _, _, _, first⟩ := Ordinary.edge_origin env start know h.accepts plain h.validity
        (fun _ _ _ stands T state v hv cv =>
          (Ordinary.standing_points h covered free so know keeps plain types returns stands T state v hv cv).1) mem edge
      have typed := refs covered formed roots ways selects R w permits src env start received h free m prior so
      exact ⟨wf, fun v hv cv => ⟨(first v hv cv).2.1, fun _ => (first v hv cv).2.2 typed⟩⟩
    | returned s act state trace ended into taken ret entry _ _ _ =>
      obtain ⟨_, ok, call⟩ := call_transfer h.accepts h.reads into state
      have grown := (Identities.acts_ok h.laws _ _ (know.states _ _ state) ok).2
      have well := ((transfersExtend _ (R.derives src) h.laws).2.2.2.2.1 _ _ grown call).2
      have resume := returning_empty_tags h covered formed free so.execution
      exact ⟨well, Ordinary.continuation_points know h.accepts plain types (.of_ways keeps) sources validity resume trace ended into
        state taken ret entry (Ordinary.standing_points h covered free so know keeps plain types returns ⟨_, trace, .inl rfl⟩)⟩
  intro b out taken x batch hx fresh cover c one
  exact prefix_filled know h.accepts plain mem initial.1 initial.2 taken hx fresh cover one

end Kernel
