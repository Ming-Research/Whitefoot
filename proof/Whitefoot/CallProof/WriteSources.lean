module

public import Whitefoot.CallProof.MemberFrozen
public import Whitefoot.CallProof.WriteSelection

/-! # Declaration and runtime inputs to member write typing [PAR-1, PAR-4] -/

@[expose] public section


namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {tc : TypeCells T} {typeOf : Q → Option T} {outside : T → Prop}
  {rootTy : Machine SourcePt → Root → Option T} {declared : Machine SourcePt → Root → T → Prop}
  {external : Machine SourcePt → Root → Prop} {listed : Machine SourcePt → Q → Place → Prop}

/-- Source contributions at a launch, independent of which later
access is disputed. A defining entry names the binding it installs.
The type reader sees the listed path, never a longer descendant. -/
structure LaunchDeclarations (c : Started SiteCode) (env : Env) (view : LaunchReading SourcePt Q T)
    (rootTy : Machine SourcePt → Root → Option T) (typeOf : Q → Option T)
    (listed : Machine SourcePt → Q → Place → Prop) (ms : Nat → Machine SourcePt) (p : Nat) : Prop where
  entries : ∀ j st g xs cs pc y k, MemberLaunch c env ms p j st g xs cs pc y k →
    ¬ Race (ms j).trace → ∀ u ∈ ((view.views g.point).member k.index).accesses,
    u.own = false → u.use.writes = true →
    (u.defines = true → ∃ key, u.place = some key ∧
      ∀ q, physical c view.views (launchDenotes view) (ms j) g k.index key q →
        DefinesAt ms j p y q.root) ∧
    ∀ key original q, u.place = some key → launchDenotes view (ms j) g k.index key original →
      Physical.Image st.redirect (Physical.Ordinary (view.views g.point) cs.length k.index key) original q →
      q.path = original.path → LaunchPlace rootTy typeOf listed (ms j) key q

/-- Runtime input about identities, including empty activations and
inherited copies. No assertion about the type walk at an access. -/
structure WriteSources (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (external : Machine SourcePt → Root → Prop) (ms : Nat → Machine SourcePt) (p : Nat) : Prop where
  words : ∀ t n s x a, t < p → MadeAt ms t n s x a → a.writes = true →
    ¬ OwnRelease (ms t) s a → WordOriginAt c env ms p t s a
  roots : ∀ j st g xs cs pc y k, MemberLaunch c env ms p j st g xs cs pc y k →
    ¬ Race (ms j).trace → ∀ t n s x a, j < t → t < p → MadeAt ms t n s x a →
    a.writes = true → ¬ OwnRelease (ms t) s a → y <+: s → ¬ OwnRoot y a.place.root →
    ((∃ d name, a.place.root = .binding d name ∧ ¬ BegunFrom c env ms p (y, 0) d) ∨
      ∃ o, a.place.root = .state o) →
    external (ms t) a.place.root ∧ (∀ i, j ≤ i → i ≤ t → a.place.root.inLifetime (ms i)) ∧
    ∀ o, a.place.root = .state o → ¬ OpenedUnder c env r ms p (y, 0) t o

end Kernel.CallProof
