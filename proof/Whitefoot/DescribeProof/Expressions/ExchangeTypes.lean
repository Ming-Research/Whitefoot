import Whitefoot.DescribeProof.Expressions.Exchange

/-!
# The type of a saved operand at the opposite write [OP-11]

A parameter's referent has a root of its own. A read can use that root,
but the write still goes through the reference. Compare both with the
type of the same source path, even after a write has changed the version.
-/

namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend Formed

variable {σ : StateSetting} {rd : ActReads σ} {B : String → Option σ.Ty}
  {fuel : Nat} {name : String} {p : Tree} {acts : List (Act σ)} {q : PlaceAt}
  {st S : State σ} {o : Option σ.Ty}

/-- The reference read while finding a known referent determines the type
of the path used at a later write. -/
private theorem known_through_type (hl : StateLaws σ)
    (hp : placeActs rd name fuel p = some (acts, q)) (w : WF st) (formed : st.actsFormed acts = true)
    (rooted : Rooted rd B st) (typed : PlaceTyped rd B p o) (after : Keeps (st.applyAll acts) S)
    {root ref : String} (hr : q.root = some root) (ht : q.through = some ref) {u : σ.Ty}
    (dest : ((valueTy S ref).bind σ.referent).bind (pathTy σ · q.path) = some u) : o = some u := by
  cases fuel with
  | zero => cases hp
  | succ fuel =>
    unfold placeActs at hp
    split at hp
    · next x steps hk =>
      obtain ⟨r, scope, hp⟩ := Option.bind_eq_some_iff.1 hp
      dsimp only at hp
      split at hp
      · obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.1 hp
        obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.1 hp
        obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.1 hp
        cases hp
        cases hr
      · cases steps with
        | nil => cases hp; cases ht
        | cons s rest =>
          dsimp only at hp
          split at hp
          · next step =>
            obtain ⟨⟨xs, path⟩, found, hp⟩ := Option.map_eq_some_iff.1 hp
            cases hp
            cases ht
            have started : ((Act.read (name ++ " reference") r [] : Act σ).formedIn st &&
              (st.perform (.read (name ++ " reference") r [])).actsFormed xs) = true := formed
            rw [Bool.and_eq_true] at started
            obtain ⟨t, _, base, same, value⟩ := value_read hl w started.1
            cases same
            have saved : valueTy S (name ++ " reference") = some t :=
              ((keeps_acts hl (perform_wf hl w started.1) started.2).trans after).value value
            change ((valueTy S (name ++ " reference")).bind σ.referent).bind (pathTy σ · path) = some u at dest
            rw [saved, ← (rooted _ _ scope).1 _ base] at dest
            obtain ⟨v, start, last⟩ := Option.bind_eq_some_iff.1 dest
            refine typed.below x (s :: rest) true path v u hk ⟨?_, steps_as _ _ _ _ _ found⟩ start last
            show (isReferentStep s || false) = true
            rw [step]
            rfl
          · obtain ⟨_, _, hp⟩ := Option.map_eq_some_iff.1 hp
            cases hp
            cases ht
    · cases hp

/-- Read the old value after the other place's offsets, if any. Every
subsequent write to this place takes a value of this same type. -/
theorem exchange_operand_type (hl : StateLaws σ)
    (hp : placeActs rd name fuel p = some (acts, q)) (w : WF st) (formed : st.actsFormed acts = true)
    (rooted : Rooted rd B st) (typed : PlaceTyped rd B p o) (after : Keeps (st.applyAll acts) S)
    (ws : WF S) (rs : Rooted rd B S)
    {read : Act σ} (reads : q.reading name = some read) (fr : read.formedIn S = true) :
    ∃ t, o = some t ∧ valueTy (S.perform read) name = some t ∧
      ∀ later, S.actsFormed later = true → Rootless later → ∀ x ver (write : Act σ),
        q.writing x ver = some write → valueTy (S.applyAll later) x = some t →
          write.WritesTyped (S.applyAll later) := by
  obtain ⟨t, _, src, same, value⟩ := place_below hl hp w formed rooted ws after rs (more := []) rfl
    (name' := name) (act := read) (by rw [List.append_nil]; exact reads) fr typed
  cases same
  refine ⟨t, src, value, ?_⟩
  intro later made quiet x ver write writes saved
  have kept := keeps_acts hl ws made
  cases through : q.through with
  | none =>
    cases root : q.root with
    | none => simp [PlaceAt.writing, through, root] at writes
    | some r =>
      simp only [PlaceAt.writing, through, root, Option.map_some, Option.some.injEq] at writes
      simp only [PlaceAt.reading, root, Option.some.injEq] at reads
      subst write read
      intro u dest
      obtain ⟨_, a, hv, ht, path⟩ := versionType_spec dest
      have base := rootTyOf_back hl ws made quiet (rootTyOf_some hv ht)
      obtain ⟨_, _, base', path', val⟩ := value_read hl ws fr
      cases base.symm.trans base'
      cases path.symm.trans path'
      cases value.symm.trans val
      exact saved
  | some ref =>
    simp only [PlaceAt.writing, through, Option.some.injEq] at writes
    subst write
    intro u dest
    cases root : q.root with
    | some r =>
      have eq := known_through_type hl hp w formed rooted typed (after.trans kept) root through dest
      cases src.symm.trans eq
      exact saved
    | none =>
      simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at reads
      subst read
      obtain ⟨_, path, val⟩ := value_readThrough hl ws fr
      cases value.symm.trans val
      obtain ⟨a, start, path⟩ := Option.bind_eq_some_iff.1 path
      obtain ⟨b, base, start⟩ := Option.bind_eq_some_iff.1 start
      change ((valueTy (S.applyAll later) ref).bind σ.referent).bind (pathTy σ · q.path) = some u at dest
      rw [kept.value base, Option.bind_some, start, Option.bind_some, path] at dest
      cases dest
      exact saved

end Kernel.DescribeProof.RootTypes
