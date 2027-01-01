module

public import Whitefoot.DescribeProof.HeldReferences.HeaderPaths
public import Whitefoot.DescribeProof.HeldReferences.Formed
public import Whitefoot.DescribeProof.KnownReferents.ExactRuns

/-!
# Where a run of a fixed place starts (#2272)

An empty run has no element to say where it starts, and dividing a run at its end or by
equal endpoints makes one. Each division advances the offset in the same storage. A run formed of
storage starts at the place of its target's path (`RefTarget.startsAt`), so the base of a
run whose divisions lead back to a fixed place is that place (`ExactRun.base`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof StateProof.Growing KnownReferents HeldReferences

variable {σ : StateSetting} {types : String → σ.Ty → Prop} {proj : String → Option String} {st : State σ}
  {root x : String} {path : SPath} {v : SValuation}

/-- The base `b` is the one a run of storage at the place `path` below `root` starts at. -/
def StartsBelow (types : String → σ.Ty → Prop) (proj : String → Option String) (st : State σ) (v : SValuation)
    (root : String) (path : SPath) (b : RunBase) : Prop :=
  ∃ (t : RefTarget) (ty : σ.Ty), t.root = root ∧ t.path = path ∧ t.projection = proj root ∧ types root ty ∧
    t.startsAt σ (contentIndex (evalAll σ v st)) (v.place t.root) (t.projection.bind (contentIn (evalAll σ v st)))
      (some ty) b = true

/-- The offset advances from the run passed to the parameter, even for an empty slice. -/
def StartsPassed (proj : String → Option String) (st : State σ) (v : SValuation) (root : String) (path : SPath)
    (b : RunBase) : Prop :=
  path = [] ∧ ∃ y es ks (original : RunBase) (k : Nat), proj root = some y ∧
    contentIn (evalAll σ v st) y = some (.range original es ks) ∧ b = original.advance k

private theorem advance_twice (b : RunBase) (k l : Nat) :
    (b.advance k).advance l = b.advance (k + l) := by
  obtain ⟨p, start⟩ := b
  cases start <;> simp [RunBase.advance, Nat.add_assoc]

private theorem advance_zero (b : RunBase) : b = b.advance 0 := by
  obtain ⟨p, start⟩ := b
  cases start <;> rfl

/-- What such a reference holds is a run, whose base is that of the run it leads back to. -/
theorem KnownReferents.ExactRun.starts (well : st.WellFormed = true)
    (exact_ : ExactRun types proj st root path x) {h : Held} (content : contentIn (evalAll σ v st) x = some h) :
    ∃ b es ks, h = .range b es ks ∧ (StartsPassed proj st v root path b ∨ StartsBelow types proj st v root path b) := by
  induction exact_ generalizing h with
  | mk x ts ty node _ each _ ih =>
    have got := val_content well (node?_mem node).1 rfl content
    simp only [nodeContent] at got
    split at got
    · next t found =>
      have mem := List.mem_of_find?_eq_some found
      have target := each t mem
      unfold RefTarget.given at got
      rw [ite_eq_left target.isRun] at got
      split at got
      · next b es ks _ =>
        split at got
        · next fits =>
          cases got
          refine ⟨b, es, ks, rfl, ?_⟩
          rcases target.kind with ⟨mode, lo, hi, y, capture⟩ | ⟨_, whole, from_⟩ | ⟨of_, same, base, ofType, is⟩
          · simp only [RefTarget.fits, capture] at fits
            split at fits
            · next b' es' ks' l u held _ _ =>
              obtain ⟨_, _, _, eq, starts⟩ := ih t mem mode lo hi y capture held
              cases eq
              rw [(of_decide_eq_true fits).1]
              rcases starts with ⟨whole, name, ps, keys, orig, k, src, val, eq⟩ | ⟨tg, ty, rt, steps, projEq, typed, start⟩
              · refine .inl ⟨whole, name, ps, keys, orig, k + l.toNat, src, val, ?_⟩
                rw [eq, advance_twice]
              · refine .inr ⟨tg, ty, rt, steps, projEq, typed, ?_⟩
                unfold RefTarget.startsAt at start ⊢
                rw [RunBase.advance_keyed]
                exact start
            · next p ks' l u held _ _ =>
              obtain ⟨_, _, _, eq, _⟩ := ih t mem mode lo hi y capture held
              cases eq
            · cases fits
          · exact .inl ⟨whole, x, es, ks, b, 0, from_, content, advance_zero b⟩
          · refine .inr ⟨t, base, target.atRoot, target.steps, same, is, ?_⟩
            rw [← ofType]
            cases kind : t.capture with
            | interval mode lo hi parent =>
              cases parent with
              | some _ =>
                rw [kind] at of_
                exact False.elim of_
              | none =>
                simp only [RefTarget.fits, kind] at fits
                exact (Bool.and_eq_true_iff.1 fits).1
            | page | segment | all =>
              simp only [RefTarget.fits, kind] at fits
              exact (Bool.and_eq_true_iff.1 fits).1
            | plain | formal | saved | element | entries =>
              rw [kind] at of_
              exact False.elim of_
        · cases got
      · cases got
    · cases got

/-- The run held starts at the place the path selects, once that place is known to cover the
run's base, and only a run a parameter was passed can be of selected entries. -/
theorem KnownReferents.ExactRun.base (laws : StateLaws σ) {a : ArrivalAt σ} (well : st.WellFormed = true)
    (cover : CoversUnder σ st a v) (exact_ : ExactRun types proj st root path x)
    (one : ∀ t u, types root t → types root u → t = u) (same : proj root = st.projectionOf root)
    {p q : Place} {rootTy : σ.Ty} {parent : Held} {s : Store} (stand : Stand σ st v root p rootTy parent)
    (typed : types root rootTy) {tg : RefTarget} (steps : tg.path = path)
    (known : pathPlace σ st v s tg p rootTy parent = some q) {b : RunBase} {es ks : List Place}
    (content : contentIn (evalAll σ v st) x = some (.range b es ks)) (covers : q.covers b.toPlace = true) :
    b.toPlace = q ∧ (b.keyed = true → StartsPassed proj st v root path b) := by
  obtain ⟨_, _, _, eq, starts⟩ := exact_.starts well content
  cases eq
  rcases starts with passed | ⟨t, ty, at_, steps', from_, is, starts⟩
  · refine ⟨?_, fun _ => passed⟩
    obtain ⟨whole, y, es', ks', orig, k, from_, held, advanced⟩ := passed
    obtain ⟨d, formal, _, rfl⟩ := projection_formal (same.symm.trans from_)
    obtain ⟨ver, version, _⟩ := Option.bind_eq_some_iff.1 stand.typed
    obtain ⟨p', h, _, place, held', _, captured⟩ := formal_captured cover (mem_of_lookup _ version) formal
    cases held.symm.trans held'
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at captured
    have here : a.place root = some p := by
      rw [← cover.2.1]
      exact stand.place
    cases here.symm.trans place
    unfold pathPlace at known
    rw [ite_eq_left (List.isEmpty_iff.2 (steps.trans whole))] at known
    cases known
    rw [advanced]
    exact captured.1.1.1.2.symm
  · obtain rfl := one _ _ is typed
    subst at_
    unfold RefTarget.startsAt at starts
    obtain ⟨plain, starts⟩ := Bool.and_eq_true_iff.1 starts
    obtain ⟨⟨el, r⟩, past, nil⟩ := (Option.any_eq_true _ _).1 starts
    refine ⟨?_, fun keyed => by rw [keyed] at plain; cases plain⟩
    have past : pastAt σ st v t b.toPlace = some (el, r) := by
      unfold pastAt
      rw [stand.typed]
      exact past
    have known := (pathPlace_alike (steps'.trans steps.symm)).trans known
    rcases past_known laws stand (from_.trans same) known with ⟨bt, _, each⟩ | no
    · obtain ⟨d, below⟩ := covers_split covers
      rw [below, each] at past
      have none_ : d = [] := (congrArg Prod.snd (Option.some.inj past)).trans (List.isEmpty_iff.1 nil)
      rw [below, none_, List.append_nil]
    · rw [no] at past
      cases past

end Kernel.DescribeProof
