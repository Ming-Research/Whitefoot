module

public import Whitefoot.RowProgress

/-! # Following atoms, places, selections and borrows through the same walk -/

@[expose] public section


namespace Kernel.RowProgress
variable {T P I : Type} [Journal T] {tc : TypeCells T} {act : ActId} {R : WalkState T → List Held → (I → Row P) → Prop}
  {Q : List Held → Prop} {x : SourceTypes T} {prm : RowParams} {src : Source}

abbrev Admits (tc : TypeCells T) (a : Kind T) (v : Held) := a.admits tc v
abbrev Placed (_ : Unit) (_ : KeyedPlace) := True

theorem entries (r : Rules tc act R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    (p q : KeyedPlace) :
    Gives R Q (Admits tc) (do Walk.keySet tc; pure (.run true)) (fun _ k => Row.mapEntries p.borrowed q.borrowed k) := by
  unfold Walk.keySet
  rw [bind_assoc]
  unfold Row.mapEntries KeyedPlace.borrowed
  simp only [Row.readKeySet]
  apply (Gives.read r q.place).bind
  intro a v fit
  cases a <;> simp only <;> try exact Gives.wrongFirst (by decide +kernel)
  rename_i ty
  split
  · rename_i key
    obtain ⟨v,rfl,fit⟩ := Kind.admits_value fit
    obtain ⟨ks, decoded⟩ := Option.isSome_iff_exists.mp (law.keys _ _ key fit)
    simp only [decoded, pure_bind]
    apply Gives.pure
    refine And.intro rfl ((sound.word _).mpr ?_)
    have valid := Prelude.KeySet.ofOwned_valid decoded
    simp only [Prelude.KeySet.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    have len : ks.keys.length < 2 ^ 64 := valid.1.2.2.1
    simp [Owned.isInt, inRange]
    omega
  · exact Gives.wrongFirst (by decide +kernel)

theorem selected (r : Rules tc act R) {A B : Type} {rel : A → B → Prop}
    {w : Walk T A} (p : Place) (j : Place → List Place → Cps B)
    (give : ∀ Q' : List Held → Prop, ∀ q ks, Gives R Q' rel w (j q ks)) (grows : Grows w := by growSuffix) :
    Gives R Q rel (do Walk.selected; w)
      (fun P k => .read p (withEntriesLength fun q ks => j q ks P k)) := by
  unfold Walk.selected
  rw [bind_assoc]
  refine (Gives.read r p).bind (j := fun v P k => withEntriesLength (fun q ks => j q ks P k) v) ?_ ?_
  · intro a v fit
    split
    · cases v with
      | owned | ref => cases fit
      | range b es deps =>
        obtain ⟨m,flag⟩ := b
        cases flag with
        | some => cases fit.1
        | none =>
          rw [pure_bind]
          exact give _ (m.below [Layout.lengths, es.length]) deps
    · exact Gives.wrongFirst (by decide +kernel)
  · intro a
    exact Grows.bind (by split <;> first | exact Grows.pure _ | exact Grows.out _) fun _ => grows

private theorem selectorBound {v : Held} {n} (h : selectorWord v = some n) : n < 2^64 := by
  unfold selectorWord at h
  split at h <;> try contradiction
  split at h <;> cases h
  omega

private theorem extentBounds {sel : RunSelector} {v : Held} {i lo hi}
    (h : sel.extent i v = some (lo,hi)) : lo < 2^64 ∧ hi < 2^64 := by
  cases sel with
  | segment =>
    unfold RunSelector.extent at h
    repeat' split at h
    all_goals try contradiction
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l,first,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,last,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact ⟨selectorBound first,selectorBound last⟩
  | all =>
    obtain ⟨n,word,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact ⟨by decide,selectorBound word⟩
  | page size =>
    obtain ⟨n,word,eq⟩ := Option.bind_eq_some_iff.mp h
    have small := selectorBound word
    obtain ⟨_,ok,out⟩ := Option.bind_eq_some_iff.mp eq
    cases out
    by_cases valid : 0 < size ∧ i * size < n
    · omega
    · simp [guard,valid] at ok

variable [DecidableEq T]

/-- A successful descriptor supplies two word endpoints even when
the segment boundary table occupies an untyped slot. -/
theorem descriptor (r : Rules tc act R) (sound : x.Sound tc prm src)
    (d : DescriptorBorrow) (q : KeyedPlace) {v : Held} {i}
    (idx : selectorWord v = some i) :
    Gives R Q (Admits tc) (Walk.descriptor tc d) (fun _ k => withDescriptor d q v k) := by
  have after : ∀ (Q' : List Held → Prop) (w : Held),
      Gives R Q' (Admits tc) (do Walk.slot tc d.sub; pure (.run false)) (fun _ k => match d.selector.extent i w with
        | none => .outside "a run past the elements of the run it is taken of"
        | some (lo,hi) => withRun (some d.sub) q.borrowed (.owned (.int 64 false lo))
            (.owned (.int 64 false hi)) k) := by
    intro Q' w
    split
    · exact Gives.halt r (by decide +kernel)
    rename_i lo hi extent
    have fits : ∀ n : Nat, n < 2^64 → (Kind.value tc.word).admits tc (.owned (.int 64 false n)) := by
      intro n small
      apply (sound.word _).mpr
      simp [Owned.isInt,inRange]
      omega
    obtain ⟨l,u⟩ := extentBounds extent
    have g := Gives.between (Q := Q') r sound (a := .ref) (base := q.borrowed) (some d.sub)
      trivial (fits lo l) (fits hi u)
    simp only [Walk.between, and_self, ↓reduceIte] at g
    exact g
  simp only [withDescriptor,idx]
  unfold Walk.descriptor
  split
  · exact (Gives.skip r _).bind fun _ w _ => after _ w
  · exact (Gives.word r sound (by decide +kernel) _).bind (fun _ w _ => after _ w)
      (by intro; simp only [Walk.slot,Walk.word]; growWalk)

set_option maxHeartbeats 1600000 in
theorem operands (r : Rules tc act R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    (scope : List (String × String)) (fuel : Nat) :
    (∀ (Q : List Held → Prop) before, Knows act before () Q → ∀ n,
      Gives R Q (Admits tc) (Walk.atom x tc prm src scope before fuel n) (fun _ k => withAtom prm src act scope fuel n k)) ∧
    (∀ (Q : List Held → Prop) before, Knows act before () Q → ∀ n,
      Gives R Q Placed (Walk.place x tc prm src scope before fuel n) (fun _ k => withPlace prm src act scope fuel n k)) ∧
    (∀ (Q : List Held → Prop) before p, Knows act before p Q → ∀ ss,
      Gives R Q Placed (Walk.steps x tc prm src scope before fuel ss) (fun _ k => withSteps prm src act scope fuel p ss k)) ∧
    (∀ (Q : List Held → Prop) before, Knows act before () Q → ∀ run,
      Gives R Q (Admits tc) (Walk.runOf x tc prm src scope before fuel run) (fun _ k => withRunOf prm src act scope fuel run k)) ∧
    (∀ (Q : List Held → Prop) before v, Knows act before v Q → ∀ a, a.admits tc v → ∀ s ss,
      Gives R Q Placed (Walk.rangeStep x tc prm src scope before fuel a s ss)
        (fun _ k => withRangeStep prm src act scope fuel v s ss k)) ∧
    (∀ (Q : List Held → Prop) before v, Knows act before v Q → ∀ ss,
      Gives R Q Placed (Walk.element x tc prm src scope before fuel ss) (fun _ k => withElement prm src act scope fuel v ss k)) := by
  induction fuel with
  | zero =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intros <;>
      simp only [Walk.atom, withAtom, Walk.place, withPlace, Walk.steps, withSteps, Walk.runOf, withRunOf,
        Walk.rangeStep, withRangeStep, Walk.element, withElement] <;> exact Gives.stop r _ _
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, elem⟩ := ih
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro Q before here n
      simp only [Walk.atom, withAtom]
      split <;> try simp only [*]
      · split <;> try simp only [*]
        · exact Gives.literal
        · exact Gives.stop r _ _
      · rename_i p _
        exact (place _ _ here p).bind fun _ q _ => Gives.consume r q.place
      · rename_i p _
        cases runBorrow? p with
        | some b => exact runOf _ _ here b
        | none =>
          simp only
          split <;> try simp only [*]
          · rename_i m set _
            exact (place _ _ here m).bind fun _ q _ =>
              (place _ _ (by exact Knows.drop (here.and fun _ ran => ran)) set).bind fun _ s _ => entries r sound law q s
          · split <;> try simp only [*]
            · split <;> try simp only [*]
              · rename_i holder _
                exact (place _ _ here holder).bind fun _ q _ => selected r q.place
                  (rel := Admits tc) (w := pure Kind.ref)
                  (fun p keys _ k => k (Held.ref p keys)) (fun _ _ _ => Gives.pure trivial)
              · exact Gives.stop r _ _
            · split <;> try simp only [*]
              · rename_i d _
                apply (place _ _ here d.base).bind
                intro _ q _
                cases idx : d.index with
                | none =>
                  simp only
                  exact descriptor r sound d q (i := 0) rfl
                | some a =>
                  simp only
                  apply (atom _ _ (by exact Knows.drop (here.and fun _ ran => ran)) a).bind
                  intro b v fit
                  split
                  · intro s post _ h
                    exact absurd (by decide +kernel) ((outside ..).mp h).1
                  · rename_i eq
                    simp at eq
                    subst b
                    obtain ⟨z,rfl,ok⟩ := word sound fit
                    exact descriptor r sound d q (i := z.toNat) (by
                      simp [inRange] at ok
                      simp [selectorWord,ok])
              · exact (place _ _ here p).bind fun _ q _ => Gives.pure trivial
      · split <;> try simp only [*]
        · rename_i b n _
          apply (place _ _ here b).bind
          intro _ q _
          unfold Walk.wordOf
          split <;> try simp only [*]
          · rename_i ok; exact Gives.pure ok
          · exact Gives.fault
        · rename_i b path _
          exact (place _ _ here b).bind fun _ q _ => Gives.read r (q.below path).place
        · split <;> try simp only [*]
          · rename_i b _
            exact (runOf _ _ here b).bind fun _ _ fit => Gives.count r fit
          · split <;> try simp only [*]
            · rename_i holder _
              exact (place _ _ here holder).bind fun _ q _ => (Gives.read r q.place).bind fun _ _ fit => Gives.count r fit
            · exact Gives.stop r _ _
        · split <;> try simp only [*]
          · rename_i holder _
            exact (place _ _ here holder).bind fun _ q _ => selected r q.place
              (fun p _ _ => Row.read p) fun _ p _ => Gives.read r p
          · exact Gives.stop r _ _
        · exact (place _ _ here _).bind fun _ q _ => Gives.read r q.place
      · exact Gives.stop r _ _
    · intro Q before here n
      simp only [Walk.place, withPlace]
      split <;> try simp only [*]
      · split <;> try simp only [*]
        · exact steps _ _ _ (by exact here.pass fun _ => rfl) _
        · exact Gives.stop r _ _
      · exact Gives.stop r _ _
    · intro Q before p here ss
      cases ss with
      | nil => simp only [Walk.steps, withSteps]; exact Gives.pure trivial
      | cons s ss =>
        simp only [Walk.steps, withSteps]
        split <;> try simp only [*]
        · split <;> try simp only [*]
          · exact steps _ _ _ (by exact here.pass fun _ => rfl) _
          · exact Gives.stop r _ _
        · split <;> try simp only [*]
          · exact steps _ _ _ (by exact here.pass fun _ => rfl) _
          · exact Gives.stop r _ _
        · apply (Gives.read r p.place).bind
          intro a v fit
          cases a <;> cases v <;> try cases fit
          · exact Gives.stop r _ _
          · exact steps _ _ _ (by exact here.and fun _ ran k ys => ran (fun h => match derefStep h .whole with
              | some (.inl q) => k { place := q, keys := h.selectors }
              | _ => .outside "a referent step of a value that is no reference") ys) _
          · cases ss with
            | nil => exact Gives.stop r _ _
            | cons s ss =>
              simp only
              split <;> try simp only [*]
              · exact range _ _ _ (by exact here.and fun _ ran => ran) _ (by constructor <;> assumption) _ _
              · exact elem _ _ _ (by exact here.and fun _ ran => ran) _
          · exact Gives.fault
        · rename_i a more _ _ _
          split <;> try simp only [*]
          · exact range _ _ _ (by exact here.pass fun _ => rfl) .ref (by exact trivial) s ss
          · split <;> try simp only [*]
            · apply (atom _ _ here.drop a).bind
              intro b v fit
              split
              · rename_i eq
                subst b
                obtain ⟨i,rfl,_⟩ := word sound fit
                cases found : prm.subscript src s with
                | none => simp only; exact Gives.stop r _ _
                | some sub =>
                  simp only
                  apply (Gives.slot r sound sub p.place i.toNat).bind
                  intro _ q _
                  refine steps _ _ { place := q, keys := p.keys } ?_ ss
                  refine here.and₂ ?_
                  intro _ _ one two k ys
                  exact (one (fun h => match h with
                    | .owned (.int 64 false i) => withSlot sub p.place i.toNat fun q => k { place := q, keys := p.keys }
                    | _ => .outside "a subscript offset that is no u64") _).trans
                      (two (fun q => k { place := q, keys := p.keys }) ys)
              · exact Gives.wrong (by decide +kernel)
            · apply (atom _ _ here.drop a).bind
              intro b v fit
              cases b with
              | value | ref | keyByte => exact Gives.fault
              | run flag =>
                cases flag with
                | true => exact Gives.fault
                | false =>
                  cases v with
                  | owned | ref => cases fit
                  | range base ps ds =>
                    simp only
                    refine Gives.bind (Gives.key r (base := base) (ds := ds) ?_) fun _ key _ =>
                      steps _ _ { p with place := p.place.entry key } ?_ ss
                    rotate_left
                    · refine here.and₂ ?_
                      intro _ _ one two k ys
                      exact (one (fun h => match h with
                        | .range _ ps _ => Row.readKeyBytes ps fun key => k { p with place := p.place.entry key }
                        | _ => .outside "a map subscript needs a map and a byte range") _).trans
                          (two (fun key => k { p with place := p.place.entry key }) ys)
                    · rintro _ ⟨used, taken, q, ran, rfl⟩
                      have back := ran (fun h => .finish (.goto h)) []
                      rw [List.append_nil] at back
                      exact (here used q (fun _ => withAtom prm src act scope fuel a fun h => .finish (.goto h)) taken).trans back
            · exact Gives.stop r _ _
        · exact Gives.stop r _ _
    · intro Q before here b
      simp only [Walk.runOf, withRunOf]
      apply (place _ _ here _).bind
      intro _ q _
      have base : ∀ Q' : List Held → Prop, Gives R Q' (Admits tc) (if b.holder.isSome then Walk.next else pure .ref)
          (fun _ k => withRunBase b.holder.isSome q k) := by
        intro Q'
        unfold withRunBase
        split
        · exact Gives.read r _
        · exact Gives.pure trivial
      have run : ∀ (Q' : List Held → Prop) (based : Sofar Held) (κ : Kind T) (v : Held), Knows act based v Q' →
          κ.admits tc v → Gives R Q' (Admits tc) (do
              let lo ← Walk.atom x tc prm src scope based.drop fuel b.lo
              let hi ← Walk.atom x tc prm src scope (based.and fun _ act => withAtom prm src act scope fuel b.lo).drop fuel b.hi
              Walk.between tc (prm.subscript src b.step) κ lo hi)
            (fun _ k => withAtom prm src act scope fuel b.lo fun lo => withAtom prm src act scope fuel b.hi fun hi =>
              withRun (prm.subscript src b.step) v lo hi k) :=
        fun _ _ _ _ here fit => (atom _ _ here.drop b.lo).bind fun _ _ hl =>
          (atom _ _ (by exact Knows.drop (here.and fun _ ran => ran)) b.hi).bind fun _ _ hu =>
            Gives.between r sound (prm.subscript src b.step) fit hl hu
      split <;> rename_i cond <;> simp only [cond, Bool.false_eq_true, ↓reduceIte] at base ⊢ <;>
        exact (base _).bind (j := fun v _ k => withAtom prm src act scope fuel b.lo fun lo =>
            withAtom prm src act scope fuel b.hi fun hi => withRun (prm.subscript src b.step) v lo hi k)
          fun κ v fit => run _ _ κ v (by exact Knows.and (here.and fun _ ran => ran) fun _ ran => ran) fit
    · intro Q before v here a fit s ss
      simp only [Walk.rangeStep, withRangeStep]
      split <;> try simp only [*]
      · rename_i l u _
        refine (atom _ _ here.drop l).bind fun _ _ hl =>
          (atom _ _ (by exact Knows.drop (here.and fun _ ran => ran)) u).bind fun _ _ hu =>
            (Gives.between r sound _ fit hl hu).bind fun _ run _ => elem _ _ run ?_ ss
        refine here.and₃ ?_
        intro _ _ _ one two three k ys
        exact (one (fun lo => withAtom prm src act scope fuel u fun hi => withRun (prm.subscript src s) v lo hi k) _).trans
          ((two (fun hi => withRun (prm.subscript src s) v _ hi k) _).trans (three k ys))
      · exact Gives.stop r _ _
    · intro Q before v here ss
      cases ss with
      | nil => simp only [Walk.element, withElement]; exact Gives.stop r _ _
      | cons s ss =>
        simp only [Walk.element, withElement]
        split <;> try simp only [*]
        · rename_i a tail _
          split <;> try simp only [*]
          · exact Gives.stop r _ _
          split <;> try simp only [*]
          · exact Gives.stop r _ _
          apply (atom _ _ here.drop a).bind
          intro b i fit
          split
          · rename_i eq
            subst b
            obtain ⟨z,rfl,_⟩ := word sound fit
            simp only
            split
            · rename_i q found
              refine steps _ _ _ ?_ _
              refine here.and ?_
              intro _ ran k ys
              refine (ran (fun h => match h with
                | .owned (.int 64 false n) =>
                  match derefStep v (.index n.toNat) with
                  | some (.inl q) => k { place := q, keys := v.selectors }
                  | _ => .outside "a subscript past the elements of a range reference"
                | _ => .outside "a subscript offset that is no u64") ys).trans ?_
              simp only [found]
            · exact Gives.halt r (by decide +kernel)
          · exact Gives.wrong (by decide +kernel)
        · exact Gives.stop r _ _

end Kernel.RowProgress
