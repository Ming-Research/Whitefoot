module

public import Whitefoot.CallProof.AccessTurns
public import Whitefoot.SourceHandles

/-! # Declaration types on both paths through an access

A live activation can have an empty binding. The comparison therefore
follows activation and object identity, independently of root contents. -/

@[expose] public section


namespace Kernel

open AccessComparison

variable {C P T Q : Type} [Code C P] {c : C} {env : Env}

/-- The declaration's lifetime, including the interval before a binding
receives its first value. -/
def Root.inLifetime (m : Machine P) : Root → Prop
  | .binding a _ => a ∈ m.store.acts
  | .constant _ => True
  | .state o | .word o | .frozen o => ∃ ob, m.obj? o = some ob ∧ ob.live = true

/-- The whole-machine reader gives every live declaration its type. The
declaration relation includes paused frames, the caller, and the creator
of an object. The caller of this interface supplies that reading (#2118). A
silent step makes no event but window records (`unrecorded`). -/
structure LiveRootTypes (c : C) (env : Env) (rootTy : Machine P → Root → Option T)
    (declared : Machine P → Root → T → Prop) : Prop where
  reads : ∀ m, Reached c env m → ∀ r t, r.inLifetime m → (rootTy m r = some t ↔ declared m r t)
  survives : ∀ m n s, Reached c env m → stepAt c env.unordered m s = some n →
    ∀ r, r.inLifetime m → r.inLifetime n → ∀ t, declared m r t → declared n r t
  silent : ∀ m n s, Reached c env m → stepAt c env.unordered m s = some n →
    unrecorded (stepEvents m n) = [] → ∀ r, (∀ a ∈ m.stepActs n s.concerns, ∀ x, r ≠ .binding a x) → r.inLifetime m →
      ∀ t, declared n r t → declared m r t
  alike : ∀ m n, Reached c env m → Reached c env n → Machine.Alike m n →
    ∀ r, r.inLifetime m → ∀ t, declared m r t ↔ declared n r t

/-- A view uses the same type table and declaration reader for resolved
and unresolved accesses. The external declaration need not yet hold a value. -/
structure MemberDeclarationTypes (tc : TypeCells T) (typeOf : Q → Option T) (outside : T → Prop)
    (rootTy : Machine P → Root → Option T) (external : Machine P → Root → Prop)
    (listed : Machine P → Q → Place → Prop) : Prop where
  roots : ∀ m r, external m r → r.inLifetime m ∧ ∃ t, rootTy m r = some t ∧ outside t
  places : ∀ m q p, listed m q p → ∀ t v, rootTy m p.root = some t →
    m.store.root? p.root = some (.owned v) →
    typeAtPath tc t v p.path = typeOf q ∨ (typeOf q = some tc.word ∧ DescriptorWordAt tc t v p.path)

namespace LiveRootTypes

variable {rootTy : Machine P → Root → Option T} {declared : Machine P → Root → T → Prop}

theorem lifetime (c : C) (env : Env) (r : Root) :
    LocalRead c env r (fun m : Machine P => r.inLifetime m) := by
  cases r with
  | binding => exact actRead c env rfl
  | constant => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  | state o | frozen o | word o =>
    constructor
    · intro m n s reach step quiet off
      simp only [Root.inLifetime, (objectRead c env _ o).silent reach step quiet off]
    · intro m n _ _ same
      simp only [Root.inLifetime, same.objects o]

theorem localRead (law : LiveRootTypes c env rootTy declared) (r : Root) (t : T) :
    LocalRead c env r (fun m => r.inLifetime m ∧ rootTy m r = some t) where
  silent := by
    intro m n s reach step quiet off
    have live := (lifetime c env r).silent reach step quiet off
    apply propext
    constructor
    · rintro ⟨a, h⟩
      have b := live.mp a
      exact ⟨b, (law.reads n (reach.tail step) r t b).mpr
        (law.survives m n s reach step r a b t ((law.reads m reach r t a).mp h))⟩
    · rintro ⟨b, h⟩
      have a := live.mpr b
      exact ⟨a, (law.reads m reach r t a).mpr
        (law.silent m n s reach step quiet r off a t ((law.reads n (reach.tail step) r t b).mp h))⟩
  alike := by
    intro m n left right same
    have live := (lifetime c env r).alike left right same
    apply propext
    rw [← live]
    exact and_congr_right fun a =>
      (law.reads m left r t a).trans ((law.alike m n left right same r a t).trans
        (law.reads n right r t (live.mp a)).symm)

/-- Use the comparison for this access, without choosing a new launch. -/
theorem transfer (law : LiveRootTypes c env rootTy declared) {m n u v : Machine P} {r : Root}
    {i : Nat} (same : Agreement c env m n u v i r) {t : T} (active : r.inLifetime m)
    (read : rootTy m r = some t) : r.inLifetime u ∧ rootTy u r = some t :=
  (same.read (law.localRead r t)).mp ⟨active, read⟩

/-- The external type is needed even if a view cannot resolve the
access. Transfer the declaration before making that distinction. -/
theorem external_type (law : LiveRootTypes c env rootTy declared)
    {tc : TypeCells T} {typeOf : Q → Option T} {outside : T → Prop}
    {external : Machine P → Root → Prop} {listed : Machine P → Q → Place → Prop}
    (members : MemberDeclarationTypes tc typeOf outside rootTy external listed)
    {m n u v : Machine P} {r : Root} {i : Nat} (same : Agreement c env m n u v i r)
    (ext : external m r) :
    r.inLifetime u ∧ ∃ t, rootTy m r = some t ∧ rootTy u r = some t ∧ outside t := by
  obtain ⟨active, t, read, out⟩ := members.roots m r ext
  obtain ⟨alive, other⟩ := law.transfer same active read
  exact ⟨alive, t, read, other, out⟩

end LiveRootTypes
end Kernel
