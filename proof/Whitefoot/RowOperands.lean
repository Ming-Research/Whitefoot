module

public import Whitefoot.RowProgress

/-! # Following atoms, places, selections and borrows through the same walk -/

@[expose] public section


namespace Kernel.RowProgress
variable {T P I : Type} [Journal T] {tc : TypeCells T} {R : WalkState T → (I → Row P) → Prop}
  {x : SourceTypes T} {prm : RowParams} {src : Source}

abbrev Admits (tc : TypeCells T) (a : Kind T) (v : Held) := a.admits tc v
abbrev Placed (_ : Unit) (_ : KeyedPlace) := True

theorem entries (r : Rules tc R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    (p q : KeyedPlace) :
    Gives R (Admits tc) (do Walk.keySet tc; pure (.run true)) (Row.mapEntries p.borrowed q.borrowed) := by
  intro s post _ h k cont
  rw [bind, Walk.keySet, bind] at h
  unfold Row.mapEntries KeyedPlace.borrowed
  simp only [Row.readKeySet]
  apply read r h
  intro a t ok v fit
  cases a <;> simp only at ok <;> try exact absurd (by decide +kernel) ((outside ..).mp ok).1
  rename_i ty
  split at ok
  · rename_i key
    obtain ⟨v,rfl,fit⟩ := Kind.admits_value fit
    obtain ⟨ks, decoded⟩ := Option.isSome_iff_exists.mp (law.keys _ _ key fit)
    simp only [decoded]
    apply cont (.run true) t ok
    refine And.intro rfl ((sound.word _).mpr ?_)
    have valid := Prelude.KeySet.ofOwned_valid decoded
    simp only [Prelude.KeySet.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    have len : ks.keys.length < 2 ^ 64 := valid.1.2.2.1
    simp [Owned.isInt, inRange]
    omega
  · exact absurd (by decide +kernel) ((outside ..).mp ok).1

theorem selected (r : Rules tc R) {A B : Type} {rel : A → B → Prop}
    {w : Walk T A} (p : Place) (j : Place → List Place → (B → Row P) → Row P)
    (give : ∀ q ks, Gives R rel w (j q ks)) :
    Gives R rel (do Walk.selected; w)
      (fun k => .read p (withEntriesLength fun q ks => j q ks k)) := by
  intro s post bound h k cont
  rw [bind, Walk.selected, bind] at h
  apply read r h
  intro a t ok v fit
  split at ok
  · cases v with
    | owned | ref => cases fit
    | range b es deps =>
      obtain ⟨m,flag⟩ := b
      obtain ⟨rfl, _⟩ := fit
      exact give (m.below [Layout.lengths, es.length]) deps bound ok k cont
  · exact absurd (by decide +kernel) ((outside ..).mp ok).1

/-- The word a page count is taken of. A number of pages is at most that word. -/
theorem counted [DecidableEq T] (r : Rules tc R) (sound : x.Sound tc prm src) (size : Nat) (p : Place) :
    Gives R (Admits tc) (do Walk.word tc "a page count of a length that is no u64"; pure (.value tc.word))
      (fun k => .read p (withPageCount size k)) := by
  intro s post _ h k cont
  rw [bind, Walk.word, bind] at h
  apply read r h
  intro a t ok v fit
  split at ok
  · rename_i eq
    subst a
    obtain ⟨z, rfl, inside⟩ := word sound fit
    simp [inRange] at inside
    have le : pageCount size z.toNat ≤ z.toNat := by
      rcases Nat.eq_zero_or_pos size with rfl | some_
      · simp [pageCount]
      · exact (pageCount_bounds none size z.toNat some_).2.2
    have found : selectorWord (.owned (.int 64 false z)) = some z.toNat := by simp [selectorWord, inside]
    simp only [withPageCount, found]
    apply cont (.value tc.word) t ok
    refine And.intro rfl ((sound.word _).mpr ?_)
    simp [Owned.isInt, inRange]
    omega
  · exact absurd (by decide +kernel) ((outside ..).mp ok).1

theorem skip {s : WalkState T} {post : Unit → WalkState T → Prop} (h : Check Walk.skip s post) :
    ∃ a t, s.rest = a :: t ∧ a ≠ some .keyByte ∧ post () (advance s t) := by
  obtain ⟨rest,off,sites⟩ := s
  match rest with
  | [] | some .keyByte :: _ => cases show TypeWalkEnd.fault = .stops from h.1
  | none :: _ | some (.value _) :: _ | some .ref :: _ | some (.run _) :: _ =>
    exact ⟨_,_,rfl,by simp,h⟩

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
theorem descriptor (r : Rules tc R) (sound : x.Sound tc prm src)
    (d : DescriptorBorrow) (q : KeyedPlace) {v : Held} {i}
    (idx : selectorWord v = some i) :
    Gives R (Admits tc) (Walk.descriptor tc d) (withDescriptor d q v) := by
  intro s post bound h k cont
  simp only [withDescriptor,idx]
  rw [Walk.descriptor] at h
  have after : ∀ t, Check (do Walk.slot tc d.sub; pure (.run false)) t post →
      ∀ w : Held, R t (fun j => match d.selector.extent i w with
        | none => .outside "a run past the elements of the run it is taken of"
        | some (lo,hi) => withRun (some d.sub) q.borrowed (.owned (.int 64 false lo))
            (.owned (.int 64 false hi)) (fun a => k a j)) := by
    intro t ok w
    split
    · exact r.outside _ _ (by decide +kernel)
    rename_i lo hi extent
    have fits : ∀ n : Nat, n < 2^64 → (Kind.value tc.word).admits tc (.owned (.int 64 false n)) := by
      intro n small
      apply (sound.word _).mpr
      simp [Owned.isInt,inRange]
      omega
    obtain ⟨l,u⟩ := extentBounds extent
    exact Gives.between r sound (a := .ref) (base := q.borrowed) (some d.sub)
      trivial (fits lo l) (fits hi u) bound (by simpa [Walk.between] using ok) k cont
  split at h <;> rw [bind] at h
  · obtain ⟨a,t,e,ne,ok⟩ := skip h
    obtain ⟨rest,o,ss⟩ := s
    change rest = _ at e
    subst rest
    apply r.read _ _ _ _ _ _ ne
    exact fun w _ => after _ ok w
  · apply readWord r sound h (by decide +kernel)
    exact fun t ok _ => after t ok _


theorem index (r : Rules tc R) (sound : x.Sound tc prm src)
    {a : Kind T} {v : Held} (fit : a.admits tc v) (p : KeyedPlace) (sub : Option Subscript)
    (w : Walk T Unit) (j : KeyedPlace → (KeyedPlace → Row P) → Row P)
    (give : ∀ q, Gives R Placed w (j q)) :
    Gives R Placed (if a = .value tc.word then match sub with
        | some sub => do Walk.slot tc sub; w
        | none => .outside "a subscript waits for part L4"
      else .outside "a subscript offset that is no u64")
      (fun k => match (generalizing := false) v with
        | .owned (.int 64 false i) => match sub with
          | some sub => withSlot sub p.place i.toNat fun q => j { place := q, keys := p.keys } k
          | none => .outside "a subscript waits for part L4"
        | _ => .outside "a subscript offset that is no u64") := by
  split
  · rename_i eq
    subst a
    obtain ⟨i,rfl,_⟩ := word sound fit
    cases sub with
    | none => exact Gives.stop r _ _
    | some sub =>
      intro s post bound h k cont
      simp only [bind] at h
      let q := p.place
      refine slot r sound h (fun a b i' => j
        { place := { q with path := q.path ++ Layout.slotPath (sub.slot a b i.toNat) }, keys := p.keys }
        (fun v => k v i')) { q with path := q.path ++ [Layout.head] }
          { q with path := q.path ++ [Layout.cap] } ?_
      exact fun _ ok _ _ => give _ bound ok k cont
  · intro s post _ h
    exact absurd (by decide +kernel) ((outside ..).mp h).1

omit [DecidableEq T] in
theorem getCheck (s : WalkState T) (post) : Check (get : Walk T (WalkState T)) s post ↔ post s s := Iff.rfl

set_option maxHeartbeats 1600000 in
theorem operands (r : Rules tc R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    (act : ActId) (scope : List (String × String)) (fuel : Nat) :
    (∀ n, Gives R (Admits tc) (Walk.atom x tc prm src scope fuel n) (fun k => withAtom prm src act scope fuel n k)) ∧
    (∀ n, Gives R Placed (Walk.place x tc prm src scope fuel n) (fun k => withPlace prm src act scope fuel n k)) ∧
    (∀ p ss, Gives R Placed (Walk.steps x tc prm src scope fuel ss) (fun k => withSteps prm src act scope fuel p ss k)) ∧
    (∀ run, Gives R (Admits tc) (Walk.runOf x tc prm src scope fuel run) (fun k => withRunOf prm src act scope fuel run k)) ∧
    (∀ a v, a.admits tc v → ∀ s ss, Gives R Placed (Walk.rangeStep x tc prm src scope fuel a s ss)
      (fun k => withRangeStep prm src act scope fuel v s ss k)) ∧
    (∀ v ss, Gives R Placed (Walk.element x tc prm src scope fuel ss) (fun k => withElement prm src act scope fuel v ss k)) := by
  induction fuel generalizing P I R with
  | zero =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro n
    · simp only [Walk.atom, withAtom]; exact Gives.stop r _ _
    · simp only [Walk.place, withPlace]; exact Gives.stop r _ _
    · intro ss; simp only [Walk.steps, withSteps]; exact Gives.stop r _ _
    · simp only [Walk.runOf, withRunOf]; exact Gives.stop r _ _
    · intro v _ s ss; simp only [Walk.rangeStep, withRangeStep]; exact Gives.stop r _ _
    · intro ss; simp only [Walk.element, withElement]; exact Gives.stop r _ _
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, elem⟩ := ih r
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro n
      simp only [Walk.atom, withAtom]
      split <;> try simp only [*]
      · split <;> try simp only [*]
        · exact Gives.literal
        · exact Gives.stop r _ _
      · rename_i p _
        exact (place p).bind fun _ q _ => Gives.consume r q.place
      · rename_i p _
        cases runBorrow? p with
        | some b => exact runOf b
        | none =>
          simp only
          split <;> try simp only [*]
          · rename_i m set _
            exact (place m).bind fun _ q _ => (place set).bind fun _ s _ => entries r sound law q s
          · split <;> try simp only [*]
            · split <;> try simp only [*]
              · rename_i holder _
                exact (place holder).bind fun _ q _ => selected (rel := Admits tc) (w := pure (Kind.ref : Kind T)) r q.place
                  (fun p keys k => k (.ref p keys)) (fun _ _ => by apply Gives.pure; trivial)
              · exact Gives.stop r _ _
            · split <;> try simp only [*]
              · rename_i d _
                apply (place d.base).bind
                intro _ q _
                cases idx : d.index with
                | none =>
                  simp only
                  exact descriptor r sound d q (i := 0) rfl
                | some a =>
                  simp only
                  apply (atom a).bind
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
              · exact (place p).bind fun _ q _ => by apply Gives.pure; trivial
      · split <;> try simp only [*]
        · rename_i b n _
          apply (place b).bind
          intro _ q _
          unfold Walk.wordOf
          split <;> try simp only [*]
          · rename_i ok; exact fun _ _ _ h _ cont => cont _ _ h _ ok
          · exact fun _ _ _ h => (untyped _ _ h).elim
        · rename_i b path _
          exact (place b).bind fun _ q _ => Gives.read r (q.below path).place
        · split <;> try simp only [*]
          · rename_i owner _
            exact (place owner).bind fun _ q _ => counted r sound _ (q.below _).place
          · exact Gives.stop r _ _
        · split <;> try simp only [*]
          · rename_i b _
            exact (runOf b).bind fun _ _ fit => Gives.count r fit
          · split <;> try simp only [*]
            · rename_i holder _
              exact (place holder).bind fun _ q _ => (Gives.read r q.place).bind fun _ _ fit => Gives.count r fit
            · split <;> try simp only [*]
              · exact (atom _).bind fun _ _ fit => Gives.count r fit
              · exact Gives.stop r _ _
        · split <;> try simp only [*]
          · rename_i holder _
            exact (place holder).bind fun _ q _ => selected r q.place
              (fun p _ => Row.read p) fun p _ => Gives.read r p
          · exact Gives.stop r _ _
        · apply (place _).bind; intro _ q _; exact Gives.read r q.place
      · exact Gives.stop r _ _
    · intro n
      simp only [Walk.place, withPlace]
      split <;> try simp only [*]
      · split <;> try simp only [*]
        · exact Gives.stop r _ _
      · exact Gives.stop r _ _
    · intro p ss
      cases ss with
      | nil => simp only [Walk.steps, withSteps]; apply Gives.pure; trivial
      | cons s ss =>
        simp only [Walk.steps, withSteps]
        split <;> try simp only [*]
        · split <;> simp only [*] <;> first | exact steps _ _ | exact Gives.stop r _ _
        · split <;> simp only [*] <;> first | exact steps _ _ | exact Gives.stop r _ _
        · apply (Gives.read r p.place).bind
          intro a v fit
          cases a <;> cases v <;> try cases fit
          · exact Gives.stop r _ _
          · exact steps _ _
          · cases ss with
            | nil => exact Gives.stop r _ _
            | cons s ss =>
              simp only
              split <;> try simp only [*]
              · exact range _ _ (by constructor <;> assumption) _ _
          · exact fun _ _ _ h => (untyped _ _ h).elim
        · rename_i a more _ _ _
          split <;> try simp only [*]
          · exact range .ref p.borrowed trivial s ss
          · split <;> try simp only [*]
            · exact (atom a).bind fun _ _ fit => index r sound fit p (prm.subscript src s) _ _ (fun q => steps q ss)
            · intro st post bound h k cont
              rw [bind,getCheck,bind] at h
              let ev := fun act => withAtom prm src act scope fuel a Operand.back
              let K := fun (t : WalkState T) (_ : List Place) =>
                Check (do Walk.keyBlock a st.offset ev; Walk.steps x tc prm src scope fuel ss) t post
              refine r.key st prm src act scope fuel a K
                (fun bs _ i => withSteps prm src act scope fuel {p with place := p.place.entry bs} ss
                  (fun v => k v i)) ?_ ?_
              · refine (ih (captureRules tc (fun t v =>
                  ∃ b ps ds, v = .range b ps ds ∧ K t ps))).1 a
                  (bounded bound (by intro; growWalk)) h (fun v _ => Operand.back v) ?_
                intro b t good v fit
                cases b with
                | run flag =>
                  cases flag
                  case true => exact (untyped _ _ good).elim
                  cases v with
                  | owned | ref => cases fit
                  | range base ps ds => exact Capture.done ⟨base,ps,ds,rfl,good⟩
                | _ => exact (untyped _ _ good).elim
              · rintro ⟨rest,o,sites⟩ ps yes
                unfold K at yes
                rw [bind] at yes
                match rest with
                | some .keyByte :: tail =>
                  let t : WalkState T := ⟨tail,o+1,sites ++ [⟨a,st.offset,o,ev⟩]⟩
                  have good : Check (Walk.steps x tc prm src scope fuel ss) t post := yes
                  have valid := bounded (w := fun _ : Unit => Walk.steps x tc prm src scope fuel ss)
                    bound (fun _ => growSteps _ _ _ _ _ _ _) () t good
                  exact ⟨tail,rfl,valid,fun _ _ => steps _ ss bound good k cont⟩
                | [] | none :: _ | some (.value _) :: _ | some .ref :: _ | some (.run _) :: _ =>
                  cases show TypeWalkEnd.fault = .stops from yes.1
            · exact Gives.stop r _ _
        · exact Gives.stop r _ _
    · intro b
      simp only [Walk.runOf, withRunOf]
      apply (place _).bind
      intro _ q _
      have base : Gives R (Admits tc) (if b.holder.isSome then Walk.next else pure .ref)
          (withRunBase b.holder.isSome q) := by
        unfold withRunBase
        split <;> try simp only [*]
        · exact Gives.read r _
        · apply Gives.pure; trivial
      split <;> rename_i cond <;> simp only [cond, Bool.false_eq_true, ↓reduceIte] at base ⊢ <;>
        exact base.bind fun _ _ hb => (atom b.lo).bind fun _ _ hl =>
          (atom b.hi).bind fun _ _ hu => Gives.between r sound (prm.subscript src b.step) hb hl hu
    · intro a v fit s ss
      simp only [Walk.rangeStep, withRangeStep]
      split <;> try simp only [*]
      · rename_i l u _
        exact (atom l).bind fun _ _ hl => (atom u).bind fun _ _ hu =>
          (Gives.between r sound _ fit hl hu).bind fun _ run _ => elem run ss
      · exact Gives.stop r _ _
    · intro v ss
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
          apply (atom a).bind
          intro b i fit
          split <;> try simp only [*]
          · rename_i eq
            subst b
            obtain ⟨z,rfl,_⟩ := word sound fit
            simp only
            split <;> try simp only [*]
            · exact fun _ _ _ _ _ _ => r.outside _ _ (by decide +kernel)
          · exact fun _ _ _ h => absurd (by decide +kernel) ((outside ..).mp h).1
        · exact Gives.stop r _ _

end Kernel.RowProgress
