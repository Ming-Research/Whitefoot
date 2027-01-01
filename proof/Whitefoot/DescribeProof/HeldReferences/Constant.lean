module

public import Whitefoot.DescribeProof.HeldReferences.Written
public import Whitefoot.DescribeProof.RootTypes.Kept
public import Whitefoot.DescribeProof.RootsFrom

/-!
# The arrival at the read of a constant

The read gives the state a root for the constant, at the constant's own storage, if it
has none yet. No other root moves and the store stays, so each reference keeps its target
(`aliveWith_constant`). The places of a constant are outside the set of places a state
keeps apart: no write is attributed to one.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs ReferencesSelect RootsMade

variable {σ : StateSetting}

/-- What the read of a constant adds to the roots of a state. -/
structure ConstantRoots (S : State σ) (a : ArrivalAt σ) (k : String) (T : State σ) : Prop where
  known : T.known = S.known
  names : T.names = S.names
  own : S.formal? (State.constRootName k) = none
  roots : ∀ q ∈ T.roots, q ∈ S.roots ∨ q = (State.constRootName k, State.constVersion k)
  root : T.rootVer (State.constRootName k) = some (State.constVersion k)
  stay : ∀ r j, S.rootVer r = some j → T.rootVer r = some j
  version : ∃ ty, (⟨State.constVersion k, .ver .base, ty⟩ : SNode σ) ∈ T.nodes
  place : a.place (State.constRootName k) = some { root := .constant k, path := [] }

theorem ConstantRoots.formals {S T : State σ} {a : ArrivalAt σ} {k : String} (c : ConstantRoots S a k T)
    (r : String) : T.formal? r = S.formal? r :=
  formal?_of_eq c.known c.names r

theorem ConstantRoots.unknown {S T : State σ} {a : ArrivalAt σ} {k : String} (c : ConstantRoots S a k T)
    (wT : T.WellFormed = true) : T.placesKnown (State.constVersion k) = false := by
  obtain ⟨_, mem⟩ := c.version
  exact unknown_of_kind wT mem trivial

theorem constant_roots (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {name k : String}
    (formed : (Act.constant name k : Act σ).formedIn S = true) {u : SValuation} {a b : ArrivalAt σ}
    (taken : ActTaken σ S u a b (.constant name k)) :
    b = a ∧ ConstantRoots S a k (S.perform (.constant name k)) := by
  obtain ⟨same, _, p, _, _, _, ⟨at_, rfl⟩, _⟩ := taken
  refine ⟨same, ?_⟩
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨ty, folded, found, _, none_, root, node⟩ := constantFormed_spec formed.2
  have made := constRoot_spec laws wS found root node
  have grown := RootTypes.constant_grows S name k
  change ConstantRoots S a k (S.constRead name k)
  have here : (S.constRead name k).rootVer (State.constRootName k) = some (State.constVersion k) :=
    (HeaderSummary.rootVer_of_roots grown.roots _).trans made.root
  refine ⟨grown.known.trans made.known, grown.names.trans made.names, ?_, ?_, here, ?_,
    ⟨ty, grown.nodes.subset made.node⟩, at_⟩
  · cases e : S.formal? (State.constRootName k) with
    | none => rfl
    | some d => exact absurd (known_off wS none_) (lookup_ne_none _ (known_of_formal e))
  · intro q mem
    rw [grown.roots] at mem
    exact made.roots q mem
  · intro r j old
    by_cases eq : r = State.constRootName k
    · subst eq
      rw [here, root j old]
    · rw [RootTypes.constant_other S name k eq]
      exact old

/-- A tracking carries over to a state that grew from another, at the same store, with the
roots it had. -/
def GrowMove (tr : Tracking σ) : Prop :=
  ∀ {S T : State σ} {u w : SValuation} {s : Store} {A : Place → σ.Ty → Prop} {x : String},
    S.WellFormed = true → T.WellFormed = true → (∀ n ∈ S.nodes, n ∈ T.nodes) →
    (∀ r, T.formal? r = S.formal? r) → KeepsInputs S u w → w.took = u.took → w.place = u.place →
    (∀ r j, S.rootVer r = some j → T.rootVer r = some j) → S.has x = true → tr S u s A x → tr T w s A x

theorem grow_types {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (stay : ∀ r j, S.rootVer r = some j → T.rootVer r = some j)
    {r k : String} {t : σ.Ty} (here : S.rootVer r = some k) (typed : S.tyOf k = some t) :
    ∃ k', T.rootVer r = some k' ∧ T.tyOf k' = some t := by
  refine ⟨k, stay r k here, ?_⟩
  rw [tyOf_cases wS wT sub (.inl (has_of_isVer (wf_rootVer wS _ (mem_of_lookup _ here))))]
  exact typed

theorem grow_ordinary : GrowMove (σ := σ) (Tracked σ) := by
  intro S T u w s A x wS wT sub formals keeps took place stay has was
  exact tracked_move wS wT sub formals keeps took (fun r _ => congrFun place r) has
    (fun _ _ _ _ _ _ _ here typed => grow_types wS wT sub stay here typed) was

theorem aliveWith_constant {tr : Tracking σ} (ordinary : ∀ {T w s B x}, Inactive T w x → tr T w s B x)
    (move : GrowMove tr) (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {name k : String}
    (formed : (Act.constant name k : Act σ).formedIn S = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : AliveWith σ S u a A (tr S u a.store A))
    (taken : ActTaken σ S u a b (.constant name k)) (output : ActOutput S (.constant name k) u w)
    (coverT : CoversUnder σ (S.perform (.constant name k)) b w) :
    AfterWith tr S u a A (.constant name k) w b A := by
  obtain ⟨same, c⟩ := constant_roots laws wS formed taken
  subst same
  obtain ⟨adds, well⟩ := perform_addsWF laws (wellFormed_iff.1 wS) _ formed
  have wT := well.wellFormed
  have sub := adds.nodes
  have keeps : KeepsInputs S u w := output.1
  unfold AfterWith
  generalize S.perform (.constant name k) = T at *
  have took : w.took = u.took := coverT.1.trans cover.1.symm
  have place : w.place = u.place := coverT.2.1.trans cover.2.1.symm
  have unknown := c.unknown wT
  have carry : ∀ x, S.has x = true → tr S u b.store A x → tr T w b.store A x := fun x has was =>
    move wS wT sub c.formals keeps took place c.stay has was
  refine ⟨?_, fun x has _ was => carry x has was⟩
  have carried : CarriedWith σ S u b A T w b A (fun _ => True) (tr S u b.store A) (tr T w b.store A) :=
    ⟨wT, sub, keeps, rfl, fun x has _ was => carry x has was, fun _ _ _ _ _ _ one => ⟨one, id⟩⟩
  refine aliveWith_next wS cover (fun _ => ordinary) al carried al.aligned al.constants ?_ ?_ ?_ ?_ ?_
  · intro x tx one
    obtain ⟨y, mem, over⟩ := al.inside x tx one
    refine ⟨y, cover_kept wS wT sub keeps (fun r ver root => .inr ⟨?_, c.formals r, rfl⟩) mem, over⟩
    obtain ⟨j, here⟩ := Option.isSome_iff_exists.1
      (Option.isSome_iff_ne_none.2 (lookup_ne_none _ root) : (S.rootVer r).isSome = true)
    exact ⟨j, mem_of_lookup _ (c.stay r j here)⟩
  · intro r d formal
    rw [← c.formals r]
    exact formal
  · intro r _ d _ _ entered
    refine ⟨?_, rfl⟩
    by_cases known : (S.rootVer d.parameter).isSome = true
    · obtain ⟨j, here⟩ := Option.isSome_iff_exists.1 known
      rw [here, ← c.stay _ _ here]
      exact entered
    · rcases c.roots _ (mem_of_lookup _ entered) with old | new
      · exact absurd (Option.isSome_iff_ne_none.2 (lookup_ne_none _ old)) known
      · exact absurd (Prod.mk.inj new).2.symm (constVersion_ne_entry k d.parameter)
  · exact fun _ _ _ _ _ _ _ _ _ _ still => ⟨still, trivial⟩
  · intro r ver mem
    rcases c.roots _ mem with old | new
    · exact .inl ⟨old, rfl, c.formals r, fun _ _ _ _ _ one => one⟩
    right
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj new
    have no : ∀ {P : Prop}, T.placesKnown (State.constVersion k) = true → P := fun known => by
      rw [unknown] at known
      cases known
    refine ⟨?_, ?_, fun _ _ _ known => no known, fun _ _ _ _ => unknown, ?_, .inr ⟨?_, ?_⟩,
      fun _ _ _ known => no known⟩
    · intro _ p ty at_ _
      obtain rfl := Option.some.inj (c.place.symm.trans at_)
      exact ⟨rfl, .inr rfl⟩
    · exact fun _ _ _ _ => ordinary fun _ _ _ _ _ _ known => no known
    · intro n old y here kind
      obtain ⟨ty, version⟩ := c.version
      obtain rfl := Option.some.inj ((node?_of_mem well.nodup version).symm.trans here)
      cases kind
    · exact (c.formals _).trans c.own
    · intro p at_ plain
      obtain rfl := Option.some.inj (c.place.symm.trans at_)
      cases plain

theorem alive_constant (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {name k : String}
    (formed : (Act.constant name k : Act σ).formedIn S = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : Alive σ S u a A)
    (taken : ActTaken σ S u a b (.constant name k)) (output : ActOutput S (.constant name k) u w)
    (coverT : CoversUnder σ (S.perform (.constant name k)) b w) :
    After σ S u a A (.constant name k) w b A :=
  aliveWith_constant (tr := Tracked σ) Inactive.tracked grow_ordinary laws wS formed cover al taken output coverT

end HeldReferences
end DescribeProof
end Kernel
