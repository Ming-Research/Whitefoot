import Fixtures.ActChecks
import Whitefoot.EntryReturnStatements

/-!
# Checks that decide an entry and a call's return under one valuation

Each check is of any setting without named constants, comes with what it
proves, and reads no execution.
-/

namespace EntryReturnInstances

open Kernel StatementInstances

/-! ## Checks, each with what it proves -/

section Checks

variable {σ : StateSetting}

def sameRoots : List (Root × Held) → List (Root × Held) → Bool
  | [], [] => true
  | (r, h) :: l, (s, k) :: m => decide (r = s) && (h.same k && sameRoots l m)
  | _, _ => false

theorem sameRoots_eq : ∀ {l m : List (Root × Held)}, sameRoots l m = true → l = m
  | [], [], _ => rfl
  | (r, h) :: l, (s, k) :: m, e => by
    simp only [sameRoots, Bool.and_eq_true, decide_eq_true_eq] at e
    rw [e.1, Held.same_eq e.2.1, sameRoots_eq e.2.2]
  | [], _ :: _, e => by simp [sameRoots] at e
  | _ :: _, [], e => by simp [sameRoots] at e

def sameStore (s t : Store) : Bool := sameRoots s.roots t.roots && decide (s.acts = t.acts)

theorem sameStore_eq {s t : Store} (h : sameStore s t = true) : s = t := by
  cases s
  cases t
  simp only [sameStore, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain rfl := sameRoots_eq h.1
  obtain rfl := h.2
  rfl

def ownedB : Held → Bool
  | .owned _ => true
  | _ => false

theorem ownedB_sound {h : Held} (e : ownedB h = true) : ∃ w, h = .owned w := by
  cases h with
  | owned w => exact ⟨w, rfl⟩
  | _ => simp [ownedB] at e

/-- The reads of clauses that read names alone, each of which holds a value,
an owned one where its type has no referent. -/
def namesRead (f : RelFrame σ.toRelSetting) (us : List ReadUse) : Bool :=
  us.all fun u => u.selection.isNone && (readHolds σ.toRelSetting f (.name u.root) &&
    (f.lookup u.root).all fun e => (σ.referent e.ty).isSome || ownedB e.held)

theorem namesRead_sound {f : RelFrame σ.toRelSetting} {us : List ReadUse} (h : namesRead f us = true) {u : ReadUse}
    (hu : u ∈ us) : u.selection = none ∧ u.available σ f := by
  have e := List.all_eq_true.mp h u hu
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at e
  obtain ⟨no, holds, owned⟩ := e
  refine ⟨no, ?_⟩
  unfold ReadUse.available
  rw [no]
  refine ⟨holds, fun e he plain => ?_⟩
  rw [he] at owned
  simp only [Option.all_some, plain, Option.isSome_none, Bool.false_or] at owned
  exact ownedB_sound owned

def refersB : Held → Bool
  | .ref .. | .range .. => true
  | _ => false

theorem refersB_sound {h : Held} (e : refersB h = true) :
    (∃ p ks, h = .ref p ks) ∨ ∃ b es ks, h = .range b es ks := by
  cases h with
  | ref p ks => exact .inl ⟨p, ks, rfl⟩
  | range b es ks => exact .inr ⟨b, es, ks, rfl⟩
  | _ => simp [refersB] at e

/-! ### An entry -/

def paramB (sig : EntrySig σ) (a : ArrivalAt σ) (x : String) (ty : σ.Ty) (isRef : Bool) : Bool :=
  (a.place x).any fun p => (a.store.get? p).any fun h => typedHeld σ h ty &&
    if isRef then σ.refValid a.history p.root && (a.place (referentName x)).any fun q => (σ.referent ty).any fun rty =>
      captureTyped σ rty (sig.ranges.lookup x) a.entry q h
    else ownedB h

def entryB (sig : EntrySig σ) (a : ArrivalAt σ) : Bool :=
  sig.formed && (sameStore a.entry a.store && (comparedApart σ sig a.entry (entryFrame σ sig a).roots &&
    ((sig.params.all fun (x, ty, isRef) => paramB sig a x ty isRef) &&
      ((sig.contract.requires.all (decideStated σ.toRelSetting (entryFrame σ sig a))) &&
        ((invariantPositions σ.toRelSetting sig.ctx).isEmpty && namesRead (entryFrame σ sig a) (entryUses σ sig))))))

theorem entryB_sound (constants : ∀ x, σ.constant x = none) {sig : EntrySig σ} {a : ArrivalAt σ}
    (h : entryB sig a = true) : EntryArrival σ sig a := by
  simp only [entryB, Bool.and_eq_true] at h
  obtain ⟨formed, store, apart, params, requires, invariants, uses⟩ := h
  refine ⟨formed, sameStore_eq store, apart, fun x ty isRef hx => ?_, fun x ty k hx => ?_, fun s hs => ?_,
    fun x c hx => ?_, fun u hu => (namesRead_sound uses hu).2⟩
  · have e := List.all_eq_true.mp params (x, ty, isRef) hx
    simp only [paramB, Option.any_eq_true, Bool.and_eq_true] at e
    obtain ⟨p, hp, held, hh, typed, e⟩ := e
    refine ⟨p, held, hp, hh, typed, fun no => ?_, fun yes => ?_⟩
    · subst no
      exact ownedB_sound e
    · subst yes
      simp only [↓reduceIte, Bool.and_eq_true, Option.any_eq_true] at e
      obtain ⟨valid, q, hq, rty, hr, captured⟩ := e
      exact ⟨valid, q, rty, hq, hr, captured⟩
  · rw [constants x] at hx
    cases hx
  · exact decideStated_holds (List.all_eq_true.mp requires s hs)
  · rw [List.isEmpty_iff.mp invariants] at hx
    cases hx

/-! ### A return -/

/-- The store `s` with the places `ps` taken from `t`. -/
def takenFrom (t : Store) : List Place → Store → Option Store
  | [], s => some s
  | p :: ps, s => (s.put p (t.get? p)).bind (takenFrom t ps)

theorem takenFrom_apart {t : Store} {q : Place} :
    ∀ {ps : List Place} {s s' : Store}, takenFrom t ps s = some s' → (∀ p ∈ ps, ¬ p.overlaps q) →
      s'.get? q = s.get? q
  | [], _, _, h, _ => by
    cases h
    rfl
  | p :: ps, s, s', h, apart => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    rw [takenFrom_apart h fun x hx => apart x (List.mem_cons_of_mem _ hx)]
    exact StateProof.get?_put_apart hu (Bool.eq_false_iff.mpr (apart p List.mem_cons_self))

/-- The one target a written reference selects, and the places of the row
there. -/
def writtenAt (st : State σ) (v : SValuation) (s : Store) (w : String × RowRegion) : Option (RefTarget × List Place) :=
  match (st.targetsOf st.nodes.length w.1).filter (RefTarget.selected v (evalAll σ v st)) with
  | [t] => (rowPlaces σ st v s w.1 t w.2).map (t, ·)
  | _ => none

theorem writtenAt_sound {st : State σ} {v : SValuation} {s : Store} {w : String × RowRegion} {t : RefTarget}
    {qs : List Place} (h : writtenAt st v s w = some (t, qs)) :
    (st.targetsOf st.nodes.length w.1).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
      rowPlaces σ st v s w.1 t w.2 = some qs := by
  unfold writtenAt at h
  split at h
  · rename_i u hu
    obtain ⟨ps, hp, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact ⟨hu, hp⟩
  · cases h

/-- The places a call's row writes in the caller's store. -/
def writtenPlaces (st : State σ) (info : CallInfo σ) (v : SValuation) (s : Store) : List Place :=
  (callWrites σ info st.canon).flatMap fun w => ((writtenAt st v s w).map (·.2)).getD []

def returnedB (st : State σ) (info : CallInfo σ) (v : SValuation) (a a' : ArrivalAt σ)
    (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting) : Bool :=
  callCompared σ st info v a.store params &&
    (((callWrites σ info st.canon).all fun w => (writtenAt st v a.store w).any fun (t, qs) => qs.all fun q =>
        attributedWrite st a t.root q && (placeApart st a t.root q (atCall := true) &&
          (placeApart st a' t.root q (atCall := true) &&
            ancestorsKept (callPlaces σ st info v a.store) a.store a'.store (t.root, q)))) &&
      (shownAlike σ st v a a' (callPlaces σ st info v a.store) &&
        (lookupsKept st a a' (callPlaces σ st info v a.store) && (namesRead (returnFrame σ params result a.store a'.store a'.history)
            (info.returnClauses.flatMap fun x => x.1.readUses) &&
          (storeTyped σ st a' && (rowExecuted σ info.callee params result a.store a'.store &&
            rowAgrees σ st info v a a' params))))))

theorem returnedB_sound (constants : ∀ x, σ.constant x = none) {st : State σ} {info : CallInfo σ} {v : SValuation}
    {a : ArrivalAt σ} {t s' : Store} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (taken : takenFrom t (writtenPlaces st info v a.store) a.store = some s')
    (h : returnedB st info v a { a with store := s' } params result = true) :
    CallReturned σ st info v a { a with store := s' } params result := by
  have kept : ∀ x y : Store, ConstantsKept σ.toRelSetting x y := by
    intro _ _ x _ _ hx
    rw [constants x] at hx
    cases hx
  simp only [returnedB, Bool.and_eq_true] at h
  obtain ⟨compared, writes, shown, found, uses, typed, executed, agrees⟩ := h
  refine ⟨⟨rfl, rfl, rfl, kept _ _⟩, compared, fun p apart => ?_, fun w hw => ?_, shown, found, fun s tag hs u hu => ?_,
    typed, kept _ _, executed, agrees⟩
  · refine takenFrom_apart taken fun q hq => ?_
    obtain ⟨w, hw, hq⟩ := List.mem_flatMap.mp hq
    cases e : writtenAt st v a.store w with
    | none => simp [e] at hq
    | some x =>
      obtain ⟨t, qs⟩ := x
      rw [e] at hq
      obtain ⟨one, places⟩ := writtenAt_sound e
      have ht : t ∈ (st.targetsOf st.nodes.length w.1).filter (RefTarget.selected v (evalAll σ v st)) := by
        rw [one]
        exact List.mem_singleton.mpr rfl
      obtain ⟨mem, selected⟩ := List.mem_filter.mp ht
      exact apart w hw t mem selected qs places q hq
  · have e := List.all_eq_true.mp writes w hw
    obtain ⟨⟨t, qs⟩, at_, e⟩ := any_some e
    obtain ⟨one, places⟩ := writtenAt_sound at_
    refine ⟨t, qs, one, places, fun q hq => ?_⟩
    have e := List.all_eq_true.mp e q hq
    simp only [Bool.and_eq_true] at e
    exact e
  · obtain ⟨no, held⟩ := namesRead_sound uses (List.mem_flatMap.mpr ⟨(s, tag), hs, hu⟩)
    refine .inl ⟨held, fun atEntry some_ => ?_⟩
    rw [no] at some_
    cases some_

/-- A clause decided true at a return holds there, whatever its route. -/
theorem exitHolds_of_decide {τ : RelSetting} {f : RelFrame τ} {result : String} {p : Stated × Option String}
    (h : decideStated τ f p.1 = true) : ExitHolds τ f result p := by
  obtain ⟨s, tag⟩ := p
  cases tag with
  | none => exact decideStated_holds h
  | some _ => exact fun _ => decideStated_holds h

/-- The inputs of the versions a call's writes make are what the store holds. -/
def inputsB (st : State σ) (info : CallInfo σ) (a' : ArrivalAt σ) (w : SValuation) : Bool :=
  (callWritten σ st info).nodes.all fun n => st.has n.name ||
    match n.kind with
    | .ver (.region _ _ src _) => sameHeld (w.own n.name) (rootContent st a' src.root)
    | _ => true

theorem inputsB_sound {st : State σ} {info : CallInfo σ} {a' : ArrivalAt σ} {w : SValuation}
    (h : inputsB st info a' w = true) : CallInputs st info a' w := by
  intro n hn new old before src row kind
  have e := List.all_eq_true.mp h n hn
  simp only [new, Bool.false_or, kind] at e
  exact sameHeld_eq e

variable [DecidableEq σ.Ty]

def argB (st : State σ) (info : CallInfo σ) (v : SValuation) (e : RootEntry σ.toRelSetting) : Bool :=
  typedHeld σ e.held e.ty &&
    (((info.values.lookup e.name).any fun x => ownedB e.held &&
        (sameHeld (contentIn (evalAll σ v st) (st.canon x)) (some e.held) && decide (st.tyOf (st.canon x) = some e.ty))) ||
      ((info.refs.lookup e.name).any fun r => sameHeld (contentIn (evalAll σ v st) (st.canon r)) (some e.held) &&
        (decide (st.tyOf (st.canon r) = some e.ty) && ((σ.referent e.ty).isSome && refersB e.held))))

def argsB (st : State σ) (info : CallInfo σ) (v : SValuation) (params : List (RootEntry σ.toRelSetting)) : Bool :=
  decide (params.map (fun e => (e.name, e.ty)) = info.ctx.params) &&
    (decide (info.contract.result :: params.map (·.name)).Nodup && params.all (argB st info v))

theorem argsB_sound {st : State σ} {info : CallInfo σ} {v : SValuation} {params : List (RootEntry σ.toRelSetting)}
    (h : argsB st info v params = true) : ReturnArgs σ st info v params := by
  simp only [argsB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, h.2.1, fun e he => ?_⟩
  have h := List.all_eq_true.mp h.2.2 e he
  simp only [argB, Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨x, hx, own, same, ty⟩ | ⟨r, hr, same, ty, some_, refers⟩
  · obtain ⟨w, hw⟩ := ownedB_sound own
    exact .inl ⟨x, w, hx, hw, sameHeld_eq same, ty⟩
  · obtain ⟨rty, hrty⟩ := Option.isSome_iff_exists.mp some_
    exact .inr ⟨r, rty, hr, sameHeld_eq same, ty, hrty, refersB_sound refers⟩

end Checks

end EntryReturnInstances
