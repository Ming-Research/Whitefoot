import Whitefoot.SecondCaseWalk
import Whitefoot.StateReadingProof
import Fixtures.FirstCaseCorners

/-!
# Each statement of the second whole program is its symbolic step

The pieces of `Whitefoot/DescribeStatements.lean` say that a row the machine
executes is the symbolic step of its edge. This fixture proves it of every
step of the second whole program's run: from the arrival at one point, the
acts of the symbolic code's edges to the next point are taken (`ActTaken`) one
after another, what they leave is what the machine holds there at each root of
that point's state and at the name of what the root refers to, and the state
covers both. A row that returns reaches the
end of the symbolic code whose value is what it returns.

Each instance is under the valuation of its own arrival, given by the
activation's witness. The statement of the pieces (`ActsTaken`) is about every
valuation a run admits, which no computation decides.

`steps` runs the machine and checks each step, and `steps_taken` says what a
passing check proves. A symbolic code of a source with one other operation is
the control: the steps of that statement fail, and no others.
-/

namespace StatementInstances

open Kernel

/-! ## Acts taken under one valuation -/

section Acts

variable {σ : StateSetting}

theorem any_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ x, o = some x ∧ p x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

/-- A valuation whose places and join choices are an arrival's. -/
def placed (v : SValuation) (a : ArrivalAt σ) : SValuation := { v with took := a.took, place := a.place }

/-- The acts of an edge are taken from an arrival, under a valuation that is
given a value for each name an act makes before that act. -/
inductive TakenUnder : State σ → List (Act σ) → ArrivalAt σ → SValuation → ArrivalAt σ → SValuation → Prop
  | nil (st : State σ) (a : ArrivalAt σ) (v : SValuation) : TakenUnder st [] a v a v
  | cons (st : State σ) (act : Act σ) (acts : List (Act σ)) (a b c : ArrivalAt σ) (v w : SValuation)
      (batch : List (String × Option Held)) :
      (∀ n ∈ st.nodes, batch.lookup n.name = none) → ActTaken σ st (v.supply batch) a b act →
      TakenUnder (st.perform act) acts b (placed (v.supply batch) b) c w → TakenUnder st (act :: acts) a v c w

def newNodesB (st : State σ) (v : SValuation) (act : Act σ) : Bool :=
  let memo := evalAll σ v (st.perform act)
  (st.perform act).nodes.all fun n => st.has n.name || (contentIn memo n.name).any fun h => typedHeld σ h n.ty

theorem newNodesB_sound {st : State σ} {v : SValuation} {act : Act σ} (h : newNodesB st v act = true) :
    NewNodesTaken σ st v act := by
  intro n hn hnew
  have e := List.all_eq_true.mp h n hn
  simp only [hnew, Bool.false_or] at e
  cases hc : contentIn (evalAll σ v (st.perform act)) n.name with
  | none => simp [hc] at e
  | some x =>
    refine ⟨rfl, fun y hy => ?_⟩
    cases hy
    simpa [hc] using e

/-- Check the selected base even if it was named before this act. -/
def measuredSourceB (st : State σ) (v : SValuation) (x : String) : Bool :=
  let memo := evalAll σ v st
  st.isVal x && st.nodes.all fun n =>
    if n.name = x then
      match contentIn memo n.name with
      | some (.owned c) => σ.typed c n.ty
      | _ => true
    else true

theorem measuredSourceB_sound {st : State σ} {v : SValuation} {x : String}
    (h : measuredSourceB st v x = true) : MeasuredSourceTyped st v x := by
  obtain ⟨val, allNodes⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨val, fun n hn eq c hc => ?_⟩
  have ok := List.all_eq_true.mp allNodes n hn
  simp only [ite_eq_left eq, hc] at ok
  exact ok

/-- `ValueTyped`, decided. -/
def valueTypedB (st : State σ) (v : SValuation) (x : String) : Bool :=
  (contentIn (evalAll σ v st) (st.canon x)).all fun h => (st.tyOf (st.canon x)).all fun t => typedHeld σ h t

theorem valueTypedB_sound {st : State σ} {v : SValuation} {x : String} (h : valueTypedB st v x = true) :
    ValueTyped st v x := by
  intro y t content type
  unfold valueTypedB at h
  rw [content, type] at h
  exact h

theorem valueTypedB_iff {st : State σ} {v : SValuation} {x : String} : valueTypedB st v x = true ↔ ValueTyped st v x := by
  refine ⟨valueTypedB_sound, fun h => ?_⟩
  unfold valueTypedB
  cases content : contentIn (evalAll σ v st) (st.canon x) with
  | none => rfl
  | some y =>
    cases type : st.tyOf (st.canon x) with
    | none => rfl
    | some t => exact h y t content type

def freshB (st : State σ) (a : ArrivalAt σ) (p : Place) : Bool :=
  st.roots.all fun r => (a.place r.1).all fun q => !q.overlaps p

theorem freshB_sound {st : State σ} {a : ArrivalAt σ} {p : Place} (h : freshB st a p = true) :
    FreshPlacement st a p := by
  intro r hr q hq
  have e := List.all_eq_true.mp h r hr
  simpa [hq] using e

/-- What a write puts at its place. -/
def written (st : State σ) (v : SValuation) : WriteKind → Option Held
  | .value x => contentIn (evalAll σ v st) (st.canon x)
  | _ => none

/-- Whether the value a write names exists. -/
def writtenHeld (st : State σ) (v : SValuation) : WriteKind → Bool
  | .value x => (written st v (.value x)).isSome
  | _ => true

theorem written_gives {st : State σ} {v : SValuation} {w : WriteKind} (h : writtenHeld st v w = true) :
    WriteGives st (evalAll σ v st) (written st v w) w := by
  cases w with
  | value x => exact ⟨rfl, h⟩
  | effect => exact True.intro
  | consumed => rfl

theorem historyKept_same {st : State σ} {a a' : ArrivalAt σ} (h : a'.history = a.history) :
    historyKept st a a' = true := by
  refine List.all_eq_true.mpr fun ⟨r, _⟩ _ => ?_
  show (a.place r).all _ = true
  cases a.place r with
  | none => rfl
  | some q =>
    show (a.store.get? q).all _ = true
    cases a.store.get? q with
    | none => rfl
    | some held => simp [h]

variable [DecidableEq σ.Ty]

/-- `TakesSlots`, decided: the last number of an element's path is its slot. -/
def takesSlotsB (base ref : Option σ.Ty) (run : Option Held) : Bool :=
  match base, (ref.bind σ.referent).bind σ.element, run with
  | some ty, some el, some (.range b es _) =>
    decide (σ.element ty = some el) &&
      es.all fun e => decide (e = b.below (σ.toRelSetting.slotPath ty (e.path.getLast?.getD 0)))
  | _, _, _ => false

theorem takesSlotsB_sound {base ref : Option σ.Ty} {run : Option Held} (h : takesSlotsB base ref run = true) :
    TakesSlots σ base ref run := by
  cases base with
  | none => cases h
  | some ty =>
    cases hr : (ref.bind σ.referent).bind σ.element with
    | none => simp only [takesSlotsB, hr, Bool.false_eq_true] at h
    | some el =>
      match run, h with
      | some (.range b es ks), h =>
        simp only [takesSlotsB, hr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        exact ⟨ty, el, b, es, ks, rfl, h.1, hr, rfl, fun e he => ⟨_, h.2 e he⟩⟩
      | none, h => simp only [takesSlotsB, hr, Bool.false_eq_true] at h
      | some (.owned _), h => simp only [takesSlotsB, hr, Bool.false_eq_true] at h
      | some (.ref _ _), h => simp only [takesSlotsB, hr, Bool.false_eq_true] at h

/-- `TypeLeads`, decided, for paths of at most `n` steps. -/
def leadsB (σ : StateSetting) [DecidableEq σ.Ty] : Nat → (Path → Option Nat) → σ.Ty → Path → σ.Ty → Bool
  | 0, _, ty, q, el => q.isEmpty && decide (ty = el)
  | n + 1, tags, ty, q, el =>
    ((q.isEmpty && decide (ty = el)) ||
      (σ.partSteps ty).any fun s =>
        match s.1, q with
        | .field f, i :: rest =>
          (σ.field ty f).any fun x => x.1 == i && leadsB σ n (fun r => tags ([i] ++ r)) x.2 rest el
        | .payload vn f, i :: rest =>
          (σ.variants ty).any (fun vs => (tags []).isSome && decide (indexIn vn vs = tags [])) &&
            (σ.payloadField ty vn f).any fun x => x.1 == i && leadsB σ n (fun r => tags ([i] ++ r)) x.2 rest el
        | _, _ => false) ||
    ((σ.element ty).toList ++ (σ.entry ty).toList).any fun mid =>
      decide (q.take ((σ.slotsPath ty).length + 1) =
        σ.toRelSetting.slotPath ty ((q.take ((σ.slotsPath ty).length + 1)).getLast?.getD 0)) &&
      leadsB σ n (fun r => tags (q.take ((σ.slotsPath ty).length + 1) ++ r)) mid
        (q.drop ((σ.slotsPath ty).length + 1)) el

theorem leadsB_sound : ∀ (n : Nat) (tags : Path → Option Nat) (ty : σ.Ty) (q : Path) (el : σ.Ty),
    leadsB σ n tags ty q el = true → TypeLeads σ tags ty q el := by
  intro n
  induction n with
  | zero =>
    intro tags ty q el h
    simp only [leadsB, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil _ _
  | succ n ih =>
    intro tags ty q el h
    rw [leadsB, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .nil _ _
    · obtain ⟨⟨s, t⟩, _, h⟩ := List.any_eq_true.1 h
      cases q with
      | nil => cases s <;> exact absurd h Bool.false_ne_true
      | cons i rest =>
        cases s with
        | field f =>
          have h : ((σ.field ty f).any fun x => x.1 == i && leadsB σ n (fun r => tags ([i] ++ r)) x.2 rest el) = true := h
          obtain ⟨⟨j, mid⟩, at_, h⟩ := any_some h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h⟩ := h
          exact .cons [j] rest mid el (.field f j mid at_) (ih _ _ _ _ h)
        | payload vn f =>
          have h : ((σ.variants ty).any (fun vs => (tags []).isSome && decide (indexIn vn vs = tags [])) &&
            (σ.payloadField ty vn f).any fun x =>
              x.1 == i && leadsB σ n (fun r => tags ([i] ++ r)) x.2 rest el) = true := h
          rw [Bool.and_eq_true] at h
          obtain ⟨variant, h⟩ := h
          obtain ⟨vs, names, variant⟩ := any_some variant
          simp only [Bool.and_eq_true, decide_eq_true_eq] at variant
          obtain ⟨⟨j, mid⟩, at_, h⟩ := any_some h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h⟩ := h
          exact .cons [j] rest mid el (.payload vn f vs j mid names at_ variant.1 variant.2) (ih _ _ _ _ h)
        | _ => exact absurd h Bool.false_ne_true
    · obtain ⟨mid, member, h⟩ := List.any_eq_true.1 h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨slot, h⟩ := h
      have step : TypeStep σ (tags []) ty (q.take ((σ.slotsPath ty).length + 1)) mid := by
        rw [slot]
        rcases List.mem_append.1 member with elem | entry
        · exact .slot _ mid (Option.mem_toList.1 elem)
        · exact .entry _ mid (Option.mem_toList.1 entry)
      have way := TypeLeads.cons _ _ mid el step (ih _ _ _ _ h)
      rwa [List.take_append_drop] at way

/-- `leadsB` finds every way, where `partSteps` lists the fields and the payloads' fields
(`StateLaws.steps_fields`, `StateLaws.steps_payloads`). -/
theorem leadsB_complete
    (fields : ∀ (ty : σ.Ty) f i el, σ.field ty f = some (i, el) → (.field f, el) ∈ σ.partSteps ty)
    (payloads : ∀ (ty : σ.Ty) vn f i el, σ.payloadField ty vn f = some (i, el) → (.payload vn f, el) ∈ σ.partSteps ty)
    {tags : Path → Option Nat} {ty : σ.Ty} {q : Path} {el : σ.Ty} (way : TypeLeads σ tags ty q el) :
    ∀ n, q.length ≤ n → leadsB σ n tags ty q el = true := by
  induction way with
  | nil tags ty =>
    intro n _
    cases n <;> simp [leadsB]
  | @cons tags ty t q mid el step _ ih =>
    intro n bound
    cases n with
    | zero =>
      cases step with
      | field => simp at bound
      | payload => simp at bound
      | slot | entry => simp [RelSetting.slotPath] at bound
    | succ n =>
      rw [leadsB, Bool.or_eq_true, Bool.or_eq_true]
      cases step with
      | field f i _ at_ =>
        refine .inl (.inr (List.any_eq_true.2 ⟨(.field f, _), fields _ _ _ _ at_, ?_⟩))
        show ((σ.field ty f).any fun x => x.1 == i && leadsB σ n (fun r => tags ([i] ++ r)) x.2 q el) = true
        rw [at_]
        show (i == i && leadsB σ n (fun r => tags ([i] ++ r)) _ q el) = true
        rw [ih n (by simpa using bound), beq_self_eq_true, Bool.true_and]
      | payload vn f vs i _ names at_ some_ variant =>
        refine .inl (.inr (List.any_eq_true.2 ⟨(.payload vn f, _), payloads _ _ _ _ _ at_, ?_⟩))
        show ((σ.variants ty).any (fun vs => (tags []).isSome && decide (indexIn vn vs = tags [])) &&
          (σ.payloadField ty vn f).any fun x =>
            x.1 == i && leadsB σ n (fun r => tags ([i] ++ r)) x.2 q el) = true
        rw [at_, names]
        show (((tags []).isSome && decide (indexIn vn vs = tags [])) &&
          (i == i && leadsB σ n (fun r => tags ([i] ++ r)) _ q el)) = true
        rw [ih n (by simpa using bound), beq_self_eq_true, some_, decide_eq_true variant]
        rfl
      | slot k mid elem | entry k mid elem =>
        have size : (σ.toRelSetting.slotPath ty k).length = (σ.slotsPath ty).length + 1 := by
          simp [RelSetting.slotPath]
        refine .inr (List.any_eq_true.2 ⟨mid, ?_, ?_⟩)
        · apply List.mem_append.2
          first | exact .inl (Option.mem_toList.2 elem) | exact .inr (Option.mem_toList.2 elem)
        rw [List.take_left' size, List.drop_left' size]
        show (decide _ && _) = true
        rw [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by simp [RelSetting.slotPath], ih n ?_⟩
        rw [List.length_append, size] at bound
        omega

/-- `LedFrom`, decided. -/
def ledB (σ : StateSetting) [DecidableEq σ.Ty] (s : Store) (u : Place) (tu : σ.Ty) (x : Place) (tx : σ.Ty) : Bool :=
  decide (x = u.below (x.path.drop u.path.length)) &&
    leadsB σ x.path.length (tagsAt s u) tu (x.path.drop u.path.length) tx

theorem ledB_sound {s : Store} {u x : Place} {tu tx : σ.Ty} (h : ledB σ s u tu x tx = true) :
    LedFrom σ s u tu x tx := by
  rw [ledB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, h.1, leadsB_sound _ _ _ _ _ h.2⟩

theorem ledB_complete
    (fields : ∀ (ty : σ.Ty) f i el, σ.field ty f = some (i, el) → (.field f, el) ∈ σ.partSteps ty)
    (payloads : ∀ (ty : σ.Ty) vn f i el, σ.payloadField ty vn f = some (i, el) → (.payload vn f, el) ∈ σ.partSteps ty)
    {s : Store} {u x : Place} {tu tx : σ.Ty} (h : LedFrom σ s u tu x tx) : ledB σ s u tu x tx = true := by
  obtain ⟨q, rfl, way⟩ := h
  have rest : (u.below q).path.drop u.path.length = q := List.drop_left' rfl
  rw [ledB, rest, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨rfl, leadsB_complete fields payloads way _ (by simp [Place.below])⟩

/-- `SelectedSource`, decided for the content and type a reference value has. -/
def selectsB (st : State σ) (v : SValuation) (s : Store) (ref : String) : Bool :=
  match contentIn (evalAll σ v st) (st.canon ref), (st.tyOf (st.canon ref)).bind σ.referent,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) with
  | some h, some ty, [t] => targetAt σ st v s t h ty
  | _, _, _ => false

/-- `TemporaryResolves`, decided. -/
def resolvesB (st : State σ) (v : SValuation) (a : ArrivalAt σ) (ref : String) : Bool :=
  !(st.holdersOf ref).isEmpty ||
    match contentIn (evalAll σ v st) (st.canon ref), (st.tyOf (st.canon ref)).bind σ.referent,
        (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) with
    | some h, some ty, [t] => targetAt σ st v a.store t h ty && decide (InputsKept st t.cond) &&
        (h.typedPlaces ty).all fun x => (ownedAt a.store x.1).isSome &&
          (rootSpots σ st v a t.root).any fun u => ledB σ a.store u.1 u.2 x.1 x.2
    | _, _, _ => false

theorem resolvesB_sound {st : State σ} {v : SValuation} {a : ArrivalAt σ} {ref : String}
    (h : resolvesB st v a ref = true) : TemporaryResolves σ st v a ref := by
  intro none_ x t ty content type referent
  unfold resolvesB at h
  rw [none_, content, type, Option.bind_some, referent] at h
  generalize one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = l at h
  match l, one, h with
  | [t], one, h =>
    have h : (targetAt σ st v a.store t x ty && decide (InputsKept st t.cond) &&
      (x.typedPlaces ty).all fun y => (ownedAt a.store y.1).isSome &&
        (rootSpots σ st v a t.root).any fun u => ledB σ a.store u.1 u.2 y.1 y.2) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨t, rfl, h.1.1, h.1.2, fun y at_ => ?_⟩
    obtain ⟨there, led⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h.2 y at_)
    obtain ⟨u, from_, led⟩ := List.any_eq_true.1 led
    exact ⟨there, u, from_, ledB_sound led⟩
  | [], _, h => exact absurd h Bool.false_ne_true
  | _ :: _ :: _, _, h => exact absurd h Bool.false_ne_true

theorem resolvesB_complete
    (fields : ∀ (ty : σ.Ty) f i el, σ.field ty f = some (i, el) → (.field f, el) ∈ σ.partSteps ty)
    (payloads : ∀ (ty : σ.Ty) vn f i el, σ.payloadField ty vn f = some (i, el) → (.payload vn f, el) ∈ σ.partSteps ty)
    {st : State σ} {v : SValuation} {a : ArrivalAt σ} {ref : String} (holds : TemporaryResolves σ st v a ref)
    {h : Held} {t ty : σ.Ty} (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (type : st.tyOf (st.canon ref) = some t) (referent : σ.referent t = some ty) : resolvesB st v a ref = true := by
  by_cases none_ : st.holdersOf ref = []
  · obtain ⟨target, one, leads, inputs, led⟩ := holds none_ h t ty content type referent
    unfold resolvesB
    rw [content, type, Option.bind_some, referent, one]
    show (_ || (targetAt σ st v a.store target h ty && decide (InputsKept st target.cond) && _)) = true
    rw [leads, decide_eq_true inputs, Bool.true_and, Bool.true_and, Bool.or_eq_true]
    refine .inr (List.all_eq_true.2 fun x at_ => ?_)
    obtain ⟨there, u, from_, way⟩ := led x at_
    exact Bool.and_eq_true_iff.2 ⟨there, List.any_eq_true.2 ⟨u, from_, ledB_complete fields payloads way⟩⟩
  · unfold resolvesB
    rw [Bool.eq_false_iff.2 fun e => none_ (List.isEmpty_iff.1 e)]
    rfl

/-- `LeavesTyped`, decided. -/
def leavesB (ty : Option σ.Ty) (h : Option Held) : Bool :=
  h.all fun g => ty.any fun t => typedHeld σ g t

omit [DecidableEq σ.Ty] in
theorem leavesB_sound {ty : Option σ.Ty} {h : Option Held} (holds : leavesB ty h = true) : LeavesTyped σ ty h := by
  rintro g rfl
  cases ty with
  | none => exact nomatch (show false = true from holds)
  | some t => exact ⟨t, rfl, holds⟩

/-- `PathCounted`, decided. -/
def countedB (st : State σ) (v : SValuation) (path : SPath) : Bool :=
  (path.canonical st.canon).subscripts.all fun x =>
    match contentIn (evalAll σ v st) x with
    | some (.owned (.int 64 false z)) => typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false)
    | _ => false

omit [DecidableEq σ.Ty] in
theorem countedB_sound {st : State σ} {v : SValuation} {path : SPath} (holds : countedB st v path = true) :
    PathCounted σ st v path := by
  intro x mem
  have one := List.all_eq_true.1 holds x mem
  split at one
  · next z eq => exact ⟨z, eq, one⟩
  · cases one

/-- Whether a value is a reference to a run. -/
def isRun : Option Held → Bool
  | some (.range ..) => true
  | _ => false

/-- The history after an act, by the place it changes or that of the root it
takes out of scope, and what it puts there. -/
abbrev HistoryOf (σ : StateSetting) := Act σ → Option Place → Option Held → σ.History → σ.History

/-- An arrival whose store an act changed at `p`, to `h` there. -/
abbrev changed (history : HistoryOf σ) (a : ArrivalAt σ) (act : Act σ) (p : Place) (h : Option Held) (s : Store) :
    ArrivalAt σ :=
  { a with store := s, history := history act (some p) h a.history }

/-- The arrival after an act, where `ActTaken` holds of it. An atomic entry
places its state where `later` does and leaves the store as it is, so the
arrival before it is one of the machine that enters. `history` gives the
history after an act that changes the store or takes a root out of scope.
There is no case for the read of a named constant, which no program here makes. -/
def takeAct (history : HistoryOf σ) (later : SValuation) (st : State σ) (v : SValuation)
    (a : ArrivalAt σ) : Act σ → Option (ArrivalAt σ)
  | .write root place w ver =>
    (placeUnder σ st v root place).bind fun p =>
      (a.store.put p (written st v w)).bind fun s =>
        if writtenHeld st v w && formalValid st a root && attributedWrite st a root p true &&
          placeApart st a root p &&
          storeTyped σ (st.perform (.write root place w ver))
            (changed history a (.write root place w ver) p (written st v w) s) &&
          historyAfter st a (changed history a (.write root place w ver) p (written st v w) s) p
            (written st v w) (w.event p) &&
          leadsAlike σ st v a root place && leavesB (st.versionType root place) (written st v w)
        then some (changed history a (.write root place w ver) p (written st v w) s) else none
  | .through ref place w ver =>
    match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) with
    | [t] =>
      (throughPlace σ st v a.store ref t place).bind fun p =>
        (a.store.put p (written st v w)).bind fun s =>
          if writtenHeld st v w && referenceValid st a v ref && attributedWrite st a t.root p true &&
            placeApart st a t.root p &&
            storeTyped σ (st.perform (.through ref place w ver))
            (changed history a (.through ref place w ver) p (written st v w) s) &&
            historyAfter st a (changed history a (.through ref place w ver) p (written st v w) s) p
              (written st v w) (w.event p) &&
            resolvesB st v a ref &&
            leavesB (((st.tyOf (st.canon ref)).bind σ.referent).bind (pathTy σ · place)) (written st v w)
          then some (changed history a (.through ref place w ver) p (written st v w) s) else none
    | _ => none
  | .declare y root x ver =>
    (a.place root).bind fun p =>
      (a.store.put p (contentIn (evalAll σ v st) (st.canon x))).bind fun s =>
        if freshB st a p && storeTyped σ (st.perform (.declare y root x ver))
            (changed history a (.declare y root x ver) p (contentIn (evalAll σ v st) (st.canon x)) s) &&
          historyAfter st a (changed history a (.declare y root x ver) p (contentIn (evalAll σ v st) (st.canon x)) s) p
            (contentIn (evalAll σ v st) (st.canon x)) (.write p) && p.path.isEmpty
        then some (changed history a (.declare y root x ver) p (contentIn (evalAll σ v st) (st.canon x)) s) else none
  | .branch c truth _ =>
    if sameHeld (contentIn (evalAll σ v st) (st.canon c)) (some (.owned (Owned.bool truth))) &&
      decide (st.tyOf (st.canon c) = some σ.truth) then some a else none
  | .binder x upper inside site =>
    if heldAt σ st a [x, upper] &&
      (st.perform (.binder x upper inside site)).facts.all fun fact =>
        !(st.facts.all (·.id != fact.id)) ||
          decideStated σ.toRelSetting
            (frameOf σ (st.perform (.binder x upper inside site))
              (evalAll σ v (st.perform (.binder x upper inside site))) a.entry a.store a.history) fact.stated
    then some a else none
  | .read name root path =>
    if newNodesB st v (.read name root path) && formalValid st a root && holderValid a root &&
      (st.versionRead root path || independentRead σ st v a name root path) &&
      (contentIn (evalAll σ v (st.perform (.read name root path)))
        ((st.perform (.read name root path)).canon name)).isSome &&
      valueTypedB (st.perform (.read name root path)) v name
    then some a else none
  | .readThrough name ref path =>
    match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)),
        st.selectedReadTargets ref v (evalAll σ v st) with
    | [t], [read] =>
      (throughReadPlace σ st v a.store ref t path).bind fun p =>
        (a.store.get? p).bind fun h =>
          if v.holds read.cond && decide (read = { t with cond := read.cond }) &&
            newNodesB st v (.readThrough name ref path) && referenceValid st a v ref &&
            sameHeld (contentIn (evalAll σ v (st.readThrough name ref path))
              ((st.readThrough name ref path).canon name)) (some h) &&
            valueTypedB (st.readThrough name ref path) v name
          then some a else none
    | _, _ => none
  | .form name root path ty extent =>
    if newNodesB st v (.form name root path ty extent) && formalValid st a root &&
      extentAt σ st v a root path ty extent &&
      (extent.isNone || st.versionRead root path ||
        independentRead σ st v a (st.formationTarget name) root path) &&
      decide ((contentIn (evalAll σ v (st.perform (.form name root path ty extent))) name).map Held.selectors =
        some (rootKeys st a root)) &&
      tagsAlike σ st v a root ((placeUnder σ st v root path).map (.ref · [])) && countedB st v path
    then some a else none
  | .refPart name ref path ty =>
    match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) with
    | [t] =>
      if newNodesB st v (.refPart name ref path ty) && referenceValid st a v ref &&
        (throughReadPlace σ st v a.store ref t path).isSome &&
        ((throughPlace σ st v a.store ref t path).all fun p => tagsAlike σ st v a t.root (some (.ref p []))) &&
        decide ((contentIn (evalAll σ v (st.perform (.refPart name ref path ty))) name).map Held.selectors =
          (contentIn (evalAll σ v st) (st.canon ref)).map Held.selectors) && countedB st v path then some a else none
    | _ => none
  | .atomic root ver ty site =>
    (later.place root).bind fun p =>
      if (st.roots.all fun rv => (st.formal? rv.1).isSome || a.place rv.1 != some p ||
          decide (st.tyOf rv.2 = some ty)) && referentsApart st a p.root &&
        sameHeld (a.store.get? p) (contentIn (evalAll σ v (st.perform (.atomic root ver ty site))) ver) &&
        newNodesB st v (.atomic root ver ty site) &&
        storeTyped σ (st.perform (.atomic root ver ty site))
          { a with place := fun r => if r = root then some p else a.place r } &&
        ((st.perform (.atomic root ver ty site)).facts.all fun fact =>
          !(st.facts.all (·.id != fact.id)) ||
            decideStated σ.toRelSetting
              (frameOf σ (st.perform (.atomic root ver ty site))
                (evalAll σ v (st.perform (.atomic root ver ty site))) a.entry a.store a.history) fact.stated) &&
        p.path.isEmpty
      then some { a with place := fun r => if r = root then some p else a.place r } else none
  | .arm s arms k site =>
    if (st.perform (.arm s arms k site)).facts.all fun fact =>
        !(st.facts.all (·.id != fact.id)) ||
          decideStated σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) fact.stated
    then some a else none
  | .constant .. | .entries .. => none
  | .formRange name len root path ty sel e =>
    if newNodesB st v (.formRange name len root path ty sel e) &&
      rangeAt σ st v a name root path ty sel (st.canonTerm e) &&
      ((sel.canonical st.canon).parent?.any (fun r => isRun (contentIn (evalAll σ v st) r)) ||
        takesSlotsB (st.versionType root path) (some ty) (v.own name) &&
          (leadsAlike σ st v a root path && runInVersion σ st v a root (v.own name))) && countedB st v path
    then some a else none
  | .slice name len ref mode lo hi ty e =>
    if newNodesB st v (.slice name len ref mode lo hi ty e) &&
      sliceAt σ st v a name ref mode lo hi ty (st.canonTerm e) &&
      (isRun (contentIn (evalAll σ v st) (st.canon ref)) ||
        takesSlotsB ((st.tyOf (st.canon ref)).bind σ.referent) (some ty) (v.own name) &&
          match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) with
          | [t] => runInVersion σ st v a t.root (v.own name)
          | _ => true)
    then some a else none
  | .measureThrough name ref path m =>
    let next := st.perform (.measureThrough name ref path m)
    match st.selectedReadTargets ref v (evalAll σ v st) with
    | [_] =>
      if newNodesB st v (.measureThrough name ref path m) && referenceValid st a v ref &&
        (contentIn (evalAll σ v next) (next.canon name)).isSome &&
        measuredSourceB next v ((st.readMeasuredThrough (st.measuredName name) ref path m).canon (st.measuredName name))
      then some a else none
    | _ => none
  | .lengthOf name ref =>
    let next := st.perform (.lengthOf name ref)
    if newNodesB st v (.lengthOf name ref) && referenceValid st a v ref &&
      (contentIn (evalAll σ v next) (next.canon name)).isSome then some a else none
  | .measureAt name root path m =>
    if newNodesB st v (.measureAt name root path m) && formalValid st a root &&
      (st.versionRead root path || st.measureKnown root path m ||
        independentRead σ st v a (st.measuredName name) root path) &&
      (contentIn (evalAll σ v (st.perform (.measureAt name root path m)))
        ((st.perform (.measureAt name root path m)).canon name)).isSome &&
      measuredSourceB (st.perform (.measureAt name root path m)) v
        ((st.readMeasured (st.measuredName name) root path m).canon (st.measuredName name))
    then some a else none
  | .lit n x t => if newNodesB st v (.lit n x t) then some a else none
  | .row n r xs t => if newNodesB st v (.row n r xs t) then some a else none
  | .construct n k fs t => if newNodesB st v (.construct n k fs t) then some a else none
  | .own n t => if newNodesB st v (.own n t) then some a else none
  | .leave r =>
    if newNodesB st v (.leave r) && historyLeft st a { a with history := history (.leave r) (a.place r) none a.history } r
    then some { a with history := history (.leave r) (a.place r) none a.history } else none

theorem takeAct_sound (constants : ∀ x, σ.constant x = none)
    {history : HistoryOf σ}
    {later : SValuation} {st : State σ} {v : SValuation}
    {a b : ArrivalAt σ} {act : Act σ} (h : takeAct history later st v a act = some b) : ActTaken σ st v a b act := by
  have kept : ∀ s t : Store, ConstantsKept σ.toRelSetting s t := by
    intro s t x ty k hx
    rw [constants x] at hx
    cases hx
  cases act with
  | write root place w ver =>
    simp only [takeAct, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, s, hs, h⟩ := h
    split at h
    · rename_i c
      cases h
      simp only [Bool.and_eq_true] at c
      obtain ⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := c
      exact ⟨p, written st v w, c1, hp, written_gives c0, hs, ⟨rfl, rfl, rfl, kept _ _⟩, c2, c3, c4, c5, c6,
        leavesB_sound c7⟩
    · cases h
  | through ref place w ver =>
    simp only [takeAct] at h
    split at h
    · rename_i t ht
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, s, hs, h⟩ := h
      split at h
      · rename_i c
        cases h
        simp only [Bool.and_eq_true] at c
        obtain ⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := c
        have hm : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) := by
          rw [ht]
          exact List.mem_singleton.mpr rfl
        obtain ⟨hm, sel⟩ := List.mem_filter.mp hm
        exact ⟨t, p, written st v w, hm, sel, ht, c1, hp, written_gives c0, hs, ⟨rfl, rfl, rfl, kept _ _⟩, c2, c3,
          c4, c5, resolvesB_sound c6, leavesB_sound c7⟩
      · cases h
    · cases h
  | declare y root x ver =>
    simp only [takeAct, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, s, hs, h⟩ := h
    split at h
    · rename_i c
      cases h
      simp only [Bool.and_eq_true] at c
      exact ⟨p, hp, hs, rfl, rfl, fun _ _ => rfl, kept _ _, freshB_sound c.1.1.1, c.1.1.2, c.1.2,
        List.isEmpty_iff.1 c.2, fun q at_q => Option.some.inj (hp.symm.trans at_q)⟩
    · cases h
  | branch c truth site =>
    simp only [takeAct] at h
    split at h
    · rename_i e
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      exact ⟨sameHeld_eq e.1, e.2, rfl⟩
    · cases h
  | binder x upper inside site =>
    simp only [takeAct] at h
    split at h
    · rename_i e
      cases h
      simp only [Bool.and_eq_true] at e
      refine ⟨rfl, e.1, fun fact hf new => ?_⟩
      have d := List.all_eq_true.mp e.2 fact hf
      simp only [new, Bool.not_true, Bool.false_or] at d
      exact decideStated_holds d
    · cases h
  | read name root path =>
    simp only [takeAct] at h
    split at h
    · rename_i e
      cases h
      simp only [Bool.and_eq_true] at e
      exact ⟨rfl, newNodesB_sound e.1.1.1.1.1, e.1.1.1.1.2, e.1.1.1.2, e.1.1.2, e.1.2, valueTypedB_sound e.2⟩
    · cases h
  | readThrough name ref path =>
    simp only [takeAct] at h
    split at h
    · rename_i t read ht hr
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, x, hx, h⟩ := h
      split at h
      · rename_i e
        cases h
        simp only [Bool.and_eq_true] at e
        obtain ⟨⟨⟨⟨⟨holds, same⟩, nodes⟩, valid⟩, content⟩, typed⟩ := e
        refine ⟨rfl, newNodesB_sound nodes, valid, t, p, x, ⟨ht, read.cond, holds, ?_⟩, hp, hx, sameHeld_eq content, valueTypedB_sound typed⟩
        exact hr.trans (congrArg (fun r => [r]) (of_decide_eq_true same))
      · cases h
    · cases h
  | form name root path ty extent =>
    simp only [takeAct] at h
    split at h
    · rename_i e
      cases h
      simp only [Bool.and_eq_true] at e
      exact ⟨rfl, newNodesB_sound e.1.1.1.1.1.1, e.1.1.1.1.1.2, e.1.1.1.1.2, e.1.1.1.2, of_decide_eq_true e.1.1.2,
        e.1.2, countedB_sound e.2⟩
    · cases h
  | refPart name ref path ty =>
    simp only [takeAct] at h
    split at h
    · rename_i t ht
      split at h
      · rename_i e
        cases h
        simp only [Bool.and_eq_true] at e
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 e.1.1.1.2
        exact ⟨rfl, newNodesB_sound e.1.1.1.1.1, e.1.1.1.1.2, t, p, ht, hp, of_decide_eq_true e.1.2,
          fun leads => by simpa only [leads, Option.all_some] using e.1.1.2, countedB_sound e.2⟩
      · cases h
    · cases h
  | atomic root ver ty site =>
    simp only [takeAct, Option.bind_eq_some_iff] at h
    obtain ⟨p, _, h⟩ := h
    split at h
    · rename_i c
      cases h
      simp only [Bool.and_eq_true] at c
      obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := c
      obtain ⟨matches_, c1⟩ := c1
      refine ⟨p, ⟨ite_eq_left rfl, c1, .inr rfl⟩, sameHeld_eq c2, rfl, rfl, fun r hr => ite_eq_right hr, fun _ _ => rfl, kept _ _,
        newNodesB_sound c3, c4, fun fact hf new => ?_, ?_, List.isEmpty_iff.1 c6, ?_⟩
      · have d := List.all_eq_true.mp c5 fact hf
        simp only [new, Bool.not_true, Bool.false_or] at d
        exact decideStated_holds d
      · exact historyKept_same rfl
      · intro rv mem ordinary placed
        have checked := List.all_eq_true.mp matches_ rv mem
        simpa [ordinary, placed] using checked
    · cases h
  | arm s arms k site =>
    simp only [takeAct] at h
    split at h
    · rename_i e
      cases h
      refine ⟨rfl, fun fact hf new => ?_⟩
      have d := List.all_eq_true.mp e fact hf
      simp only [new, Bool.not_true, Bool.false_or] at d
      exact decideStated_holds d
    · cases h
  | constant | entries => simp [takeAct] at h
  | formRange name len root path ty sel e =>
    simp only [takeAct, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨c, rfl⟩ := h
    simp only [Bool.and_eq_true] at c
    refine ⟨rfl, newNodesB_sound c.1.1.1, c.1.1.2, fun one => ?_, countedB_sound c.2⟩
    rcases Bool.or_eq_true_iff.1 c.1.2 with run | slots
    · obtain ⟨r, parent, run⟩ := any_some run
      unfold isRun at run
      split at run
      · next b es ks held => exact absurd held (one r b es ks parent)
      · cases run
    · rw [Bool.and_eq_true, Bool.and_eq_true] at slots
      exact ⟨takesSlotsB_sound slots.1, slots.2⟩
  | slice name len ref mode lo hi ty e =>
    simp only [takeAct, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨c, rfl⟩ := h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at c
    refine ⟨rfl, newNodesB_sound c.1.1, c.1.2, fun one => ?_⟩
    rcases c.2 with run | slots
    · unfold isRun at run
      split at run
      · next b es ks held => exact absurd held (one b es ks)
      · cases run
    · refine ⟨takesSlotsB_sound slots.1, fun t eq => ?_⟩
      have within := slots.2
      rw [eq] at within
      exact within
  | measureThrough name ref path m =>
    simp only [takeAct] at h
    split at h
    · rename_i t selected
      split at h
      · rename_i e
        cases h
        simp only [Bool.and_eq_true] at e
        exact ⟨rfl, newNodesB_sound e.1.1.1, e.1.1.2, ⟨t, selected⟩, e.1.2, measuredSourceB_sound e.2⟩
      · cases h
    · cases h
  | lengthOf name ref =>
    simp only [takeAct] at h
    split at h
    · rename_i e
      cases h
      simp only [Bool.and_eq_true] at e
      exact ⟨rfl, newNodesB_sound e.1.1, e.1.2, e.2⟩
    · cases h
  | measureAt name root path m =>
    simp only [takeAct] at h
    split at h
    · rename_i c
      cases h
      simp only [Bool.and_eq_true] at c
      exact ⟨rfl, newNodesB_sound c.1.1.1.1, c.1.1.1.2, c.1.1.2, c.1.2, measuredSourceB_sound c.2⟩
    · cases h
  | leave root =>
    simp only [takeAct] at h
    split at h
    · rename_i e
      cases h
      simp only [Bool.and_eq_true] at e
      exact ⟨rfl, newNodesB_sound e.1, e.2⟩
    · cases h
  | lit | row | construct | own =>
    simp only [takeAct] at h
    split at h
    · rename_i e
      cases h
      exact ⟨rfl, newNodesB_sound e⟩
    · cases h

/-- What a valuation gives a name. -/
def valueIn (w : SValuation) (x : String) : Option Held :=
  match w.own x with
  | some h => some h
  | none => (w.base x).map Held.owned

/-- The value `w` gives each name an act makes. -/
def supplied (st : State σ) (act : Act σ) (w : SValuation) : List (String × Option Held) :=
  ((st.perform act).nodes.filter fun n => !st.has n.name).map fun n => (n.name, valueIn w n.name)

/-- The arrival and the valuation after a list of acts, the names they make
given the values they have in `later`, and the histories `history` gives. -/
def takeActsWith (history : HistoryOf σ) (later : SValuation) :
    State σ → List (Act σ) → ArrivalAt σ → SValuation → Option (ArrivalAt σ × SValuation)
  | _, [], a, v => some (a, v)
  | st, act :: acts, a, v =>
    if st.nodes.all fun n => ((supplied st act later).lookup n.name).isNone then
      (takeAct history later st (v.supply (supplied st act later)) a act).bind fun b =>
        takeActsWith history later (st.perform act) acts b (placed (v.supply (supplied st act later)) b)
    else none

/-- The same in one history, for a setting that reads none. -/
abbrev takeActs (later : SValuation) :
    State σ → List (Act σ) → ArrivalAt σ → SValuation → Option (ArrivalAt σ × SValuation) :=
  takeActsWith (fun _ _ _ h => h) later

theorem takeActs_sound (constants : ∀ x, σ.constant x = none)
    {history : HistoryOf σ}
    {later : SValuation} :
    ∀ {acts : List (Act σ)} {st : State σ} {a : ArrivalAt σ} {v : SValuation} {x : ArrivalAt σ × SValuation},
      takeActsWith history later st acts a v = some x → TakenUnder st acts a v x.1 x.2
  | [], st, a, v, x, h => by
    simp only [takeActsWith, Option.some.injEq] at h
    subst h
    exact .nil st a v
  | act :: acts, st, a, v, x, h => by
    simp only [takeActsWith] at h
    split at h
    · rename_i fresh
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, h⟩ := h
      exact .cons st act acts a b x.1 v x.2 _
        (fun n hn => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp fresh n hn))
        (takeAct_sound constants hb) (takeActs_sound constants h)
    · cases h

end Acts

/-! ## The edges from one machine point to the next -/

section Edges

variable {σ : StateSetting}

/-- The values a call's `out` parameters are given. -/
def argsOf (st : State σ) (v : SValuation) (info : CallInfo σ) : Option (List Owned) :=
  info.values.mapM fun x =>
    match contentIn (evalAll σ v st) (st.canon x.2) with
    | some (.owned o) => some o
    | _ => none

/-- The edges of a symbolic code from the arrival `a0` at the point `p`, each
with its acts taken and the state of the point it reaches covering what they
leave. Across a loop's header the values of the state before the loop stay as
they were, and each root the loop writes has what the store holds. Across a
call the values before it stay, its result is what `returned` says of the
callee and the arguments, and the arrival after it differs from the one before
in the store alone. -/
inductive Way (c : SrcCode σ) (derives : State σ → Obligation → Bool)
    (returned : String → List Owned → Option Owned) (p : SPt) (a0 : ArrivalAt σ) (v0 : SValuation) :
    SPt → ArrivalAt σ → SValuation → Prop
  | start : Way c derives returned p a0 v0 p a0 v0
  | step (r q : SPt) (acts : List (Act σ)) (st to_ : State σ) (a b : ArrivalAt σ) (v w : SValuation) :
      Way c derives returned p a0 v0 r a v → SymCode.into c q = .step r acts → stateAt c derives r = some st →
      TakenUnder st acts a v b w → stateAt c derives q = some to_ → CoversUnder σ to_ b (placed w b) →
      Way c derives returned p a0 v0 q b (placed w b)
  | header (input : SPt × List (Act σ)) (next : Bool) (q e : SPt) (eacts : List (Act σ)) (h : HeaderInfo)
      (entering st to_ : State σ) (a b : ArrivalAt σ) (v w w' : SValuation) :
      Way c derives returned p a0 v0 input.1 a v → SymCode.into c q = .header e eacts h →
      (next = false ∧ input = (e, eacts) ∨ next = true ∧ input ∈ SymCode.nextInputs c q) →
      stateAt c derives e = some entering → stateAt c derives input.1 = some st →
      TakenUnder st input.2 a v b w → KeepsInputs (entering.applyAll eacts) w w' →
      (∀ x ∈ h.rootValues (entering.applyAll eacts) b, w'.own x.1 = x.2) →
      BinderHolds σ h (entering.applyAll eacts) b next → stateAt c derives q = some to_ →
      CoversUnder σ to_ b w' → Way c derives returned p a0 v0 q b w'
  | call (r q : SPt) (before after : List (Act σ)) (info : CallInfo σ) (st to_ : State σ)
      (a a1 a2 b : ArrivalAt σ) (v v1 v2 w : SValuation) (args : List Owned) (result : Owned) :
      Way c derives returned p a0 v0 r a v → SymCode.into c q = .continuation r before info after →
      stateAt c derives r = some st → TakenUnder st before a v a1 v1 →
      a2.entry = a1.entry → a2.place = a1.place → a2.took = a1.took →
      KeepsInputs (st.applyAll before) v1 v2 → argsOf (st.applyAll before) v1 info = some args →
      returned info.callee args = some result →
      contentIn (evalAll σ v2 (callContinuation σ (st.applyAll before) info)) info.result = some (.owned result) →
      CoversUnder σ (callContinuation σ (st.applyAll before) info) a2 v2 →
      TakenUnder (callContinuation σ (st.applyAll before) info) after a2 v2 b w →
      stateAt c derives q = some to_ → CoversUnder σ to_ b (placed w b) →
      Way c derives returned p a0 v0 q b (placed w b)

def coversB (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Bool :=
  (checkCovers σ st a (placed v a) fun _ => "").problems.isEmpty

theorem coversB_sound {st : State σ} {a : ArrivalAt σ} {v : SValuation} (h : coversB st a v = true) :
    CoversUnder σ st a (placed v a) :=
  checkCovers_sound (List.isEmpty_iff.mp h) rfl rfl

def keepsB (st : State σ) (v w : SValuation) : Bool :=
  let m := evalAll σ v st
  let m' := evalAll σ w st
  st.nodes.all fun n => sameHeld (contentIn m n.name) (contentIn m' n.name)

theorem keepsB_sound {st : State σ} {v w : SValuation} (h : keepsB st v w = true) : KeepsInputs st v w :=
  fun n hn => sameHeld_eq (List.all_eq_true.mp h n hn)

def binderB (h : HeaderInfo) (st : State σ) (a : ArrivalAt σ) (next : Bool) : Bool :=
  h.counted.all fun b =>
    match a.place b.root, (if next then a.place b.next else (st.names.lookup b.lower).bind a.place) with
    | some p, some q => sameHeld (a.store.get? p) (a.store.get? q)
    | _, _ => false

theorem binderB_sound {h : HeaderInfo} {st : State σ} {a : ArrivalAt σ} {next : Bool}
    (e : binderB h st a next = true) : BinderHolds σ h st a next := by
  intro b hb
  unfold binderB at e
  rw [Option.mem_def.mp hb, Option.all_some] at e
  split at e
  · rename_i p q hp hq
    exact ⟨p, q, hp, hq, sameHeld_eq e⟩
  · cases e

/-- The valuation that keeps the names of `st` and takes the others from
`later`. -/
def renewed (st : State σ) (v later : SValuation) : SValuation :=
  { v with
    base := fun x => if st.has x then v.base x else later.base x
    own := fun x => if st.has x then v.own x else later.own x }

/-- The input of a header on the way from `p`: `p` itself where the loop's
body goes on from it, or else the one that enters the loop. -/
def headerInput (c : SrcCode σ) (p q e : SPt) (eacts : List (Act σ)) : (SPt × List (Act σ)) × Bool :=
  match (SymCode.nextInputs c q).find? (·.1 == p) with
  | some x => (x, true)
  | none => ((e, eacts), false)

theorem headerInput_spec (c : SrcCode σ) (p q e : SPt) (eacts : List (Act σ)) :
    (headerInput c p q e eacts).2 = false ∧ (headerInput c p q e eacts).1 = (e, eacts) ∨
      (headerInput c p q e eacts).2 = true ∧ (headerInput c p q e eacts).1 ∈ SymCode.nextInputs c q := by
  unfold headerInput
  split
  · rename_i x hx
    exact .inr ⟨rfl, List.mem_of_find?_eq_some hx⟩
  · exact .inl ⟨rfl, rfl⟩

variable [DecidableEq σ.Ty]

/-- The arrival and the valuation at `q` after the edges from `p`, found from
`q` backwards. `store` is what the machine's store is when a callee's row
returns, where the call runs one. -/
def reach (c : SrcCode σ) (derives : State σ → Obligation → Bool) (returned : String → List Owned → Option Owned)
    (store : Option Store) (later : SValuation) (p : SPt) (a0 : ArrivalAt σ) (v0 : SValuation) :
    Nat → SPt → Option (ArrivalAt σ × SValuation)
  | 0, _ => none
  | n + 1, q =>
    if q = p then some (a0, v0) else
    match SymCode.into c q with
    | .step r acts =>
      (reach c derives returned store later p a0 v0 n r).bind fun x => (stateAt c derives r).bind fun st =>
        (takeActs later st acts x.1 x.2).bind fun y => (stateAt c derives q).bind fun to_ =>
          if coversB to_ y.1 y.2 then some (y.1, placed y.2 y.1) else none
    | .header e eacts h =>
      (reach c derives returned store later p a0 v0 n (headerInput c p q e eacts).1.1).bind fun x =>
        (stateAt c derives e).bind fun entering =>
        (stateAt c derives (headerInput c p q e eacts).1.1).bind fun st =>
        (takeActs later st (headerInput c p q e eacts).1.2 x.1 x.2).bind fun y =>
        (stateAt c derives q).bind fun to_ =>
          if keepsB (entering.applyAll eacts) y.2 (placed (renewed (entering.applyAll eacts) y.2 later) y.1) &&
            ((h.rootValues (entering.applyAll eacts) y.1).all fun z =>
              sameHeld ((placed (renewed (entering.applyAll eacts) y.2 later) y.1).own z.1) z.2) &&
            binderB h (entering.applyAll eacts) y.1 (headerInput c p q e eacts).2 &&
            coversB to_ y.1 (renewed (entering.applyAll eacts) y.2 later)
          then some (y.1, placed (renewed (entering.applyAll eacts) y.2 later) y.1) else none
    | .continuation r before info after =>
      (reach c derives returned store later p a0 v0 n r).bind fun x => (stateAt c derives r).bind fun st =>
        (takeActs later st before x.1 x.2).bind fun y =>
        (argsOf (st.applyAll before) y.2 info).bind fun args =>
        (returned info.callee args).bind fun result =>
          let a2 : ArrivalAt σ := { y.1 with store := store.getD y.1.store }
          let u := (renewed (st.applyAll before) y.2 later).supply [(info.result, some (.owned result))]
          let after_ := callContinuation σ (st.applyAll before) info
          if keepsB (st.applyAll before) y.2 (placed u a2) &&
            sameHeld (contentIn (evalAll σ (placed u a2) after_) info.result) (some (.owned result)) &&
            coversB after_ a2 u
          then (takeActs later after_ after a2 (placed u a2)).bind fun z => (stateAt c derives q).bind fun to_ =>
            if coversB to_ z.1 z.2 then some (z.1, placed z.2 z.1) else none
          else none
    | _ => none

theorem reach_sound (constants : ∀ x, σ.constant x = none)
    {c : SrcCode σ}
    {derives : State σ → Obligation → Bool} {returned : String → List Owned → Option Owned} {store : Option Store}
    {later : SValuation} {p : SPt} {a0 : ArrivalAt σ} {v0 : SValuation} :
    ∀ {n : Nat} {q : SPt} {x : ArrivalAt σ × SValuation},
      reach c derives returned store later p a0 v0 n q = some x → Way c derives returned p a0 v0 q x.1 x.2
  | 0, _, _, h => by simp [reach] at h
  | n + 1, q, x, h => by
    rw [reach] at h
    split at h
    · rename_i e
      cases h
      subst e
      exact .start
    · split at h
      · rename_i r acts into
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨y, hy, st, hst, z, hz, to_, hto, h⟩ := h
        split at h
        · rename_i cov
          cases h
          exact .step r q acts st to_ y.1 z.1 y.2 z.2 (reach_sound constants hy) into hst (takeActs_sound constants hz)
            hto (coversB_sound cov)
        · cases h
      · rename_i e eacts info into
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨y, hy, entering, hen, st, hst, z, hz, to_, hto, h⟩ := h
        split at h
        · rename_i ok
          cases h
          simp only [Bool.and_eq_true] at ok
          obtain ⟨⟨⟨keeps, roots⟩, binder⟩, cov⟩ := ok
          exact .header (headerInput c p q e eacts).1 (headerInput c p q e eacts).2 q e eacts info entering st to_ y.1
            z.1 y.2 z.2 _ (reach_sound constants hy) into (headerInput_spec c p q e eacts) hen hst
            (takeActs_sound constants hz) (keepsB_sound keeps)
            (fun w hw => sameHeld_eq (List.all_eq_true.mp roots w hw)) (binderB_sound binder) hto (coversB_sound cov)
        · cases h
      · rename_i r before info after into
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨y, hy, st, hst, z, hz, args, hargs, result, hres, h⟩ := h
        split at h
        · rename_i ok
          simp only [Bool.and_eq_true] at ok
          obtain ⟨⟨keeps, res⟩, cov⟩ := ok
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨w, hw, to_, hto, h⟩ := h
          split at h
          · rename_i cov'
            cases h
            exact .call r q before after info st to_ y.1 z.1 { z.1 with store := store.getD z.1.store } w.1 y.2 z.2 _
              w.2 args result (reach_sound constants hy) into hst (takeActs_sound constants hz) rfl rfl rfl
              (keepsB_sound keeps) hargs hres (sameHeld_eq res) (coversB_sound cov) (takeActs_sound constants hw) hto
              (coversB_sound cov')
          · cases h
        · cases h
      · cases h

end Edges

/-! ## The second program's run -/

abbrev Code2 := SrcCode secondCaseStateSetting

/-- A step of the program: from a point to the next point its activation is
at, a call's callee having run between them; or from a point whose row
returns. -/
abbrev Step := SourcePt × Option SourcePt

def start (c : Code2) : FactsCarry :=
  factsStart (SecondCaseWalk.spec c) (Machine.start secondCaseCode)

/-- The machine and the records after one step and more, or none. -/
inductive After (c : Code2) : FactsCarry → FactsCarry → Prop
  | refl (k : FactsCarry) : After c k k
  | step (k0 k : FactsCarry) (m : Machine SourcePt) :
      After c k0 k → m ∈ nextMachines secondCaseCode ({} : Env).unordered k.prev →
      After c k0 (SecondCaseWalk.advance c k m)

def reading (k : FactsCarry) (f : Frame SourcePt) : ArrivalAt secondCaseStateSetting :=
  arrivalRead secondCaseStateSetting ValidityDigest.ofTrace referentBinding (some k.records) [] f k.prev

def valuation (k : FactsCarry) (f : Frame SourcePt) : SValuation :=
  witnessValuation secondCaseSource (reading k f) f.act f.point ((k.wits.lookup f.act).getD { last := f.point })

/-- What the row of a frame returns, where it returns. -/
def rowReturns (k : FactsCarry) (f : Frame SourcePt) : Option Owned :=
  match k.prev.strand? [] with
  | none => none
  | some st =>
    match execRow st.reach (Code.rowAt secondCaseCode f.point f.act) k.prev.store [] with
    | .ok _ _ (.ret [v]) => some v
    | _ => none

/-- The frame of another activation than `act` that the next step runs: a
callee's, whose row returns. -/
def calleeOf (k : FactsCarry) (act : ActId) : Option (Frame SourcePt) :=
  match readyOf k.prev with
  | [(_, g)] => if g.act = act then none else some g
  | _ => none

/-- What a call returns: what the callee's row returns, or what the operation
gives where the row makes the call itself. -/
def returnedBy (k : FactsCarry) (act : ActId) (callee : String) (args : List Owned) : Option Owned :=
  match calleeOf k act with
  | some g => rowReturns k g
  | none => secondCaseStateSetting.apply callee args

/-- The names an arrival at a state is compared at: the state's roots, and for
each the name of what it refers to, which a binding that holds a reference
gives though it is no root of the state. -/
def namesOf {σ : StateSetting} (st : State σ) : List String := st.roots.flatMap fun r => [r.1, referentName r.1]

/-- The activation at `p` goes on to `q`, and the machine's arrival there is
where the edges of the symbolic code from `p` lead. -/
def GoesOn (c : Code2) (p q : SourcePt) : Prop :=
  ∃ (k0 k : FactsCarry) (m : Machine SourcePt) (f f' : Frame SourcePt)
    (b : ArrivalAt secondCaseStateSetting) (w : SValuation) (st : State secondCaseStateSetting),
    After c (start c) k0 ∧ After c k0 k ∧ m ∈ nextMachines secondCaseCode ({} : Env).unordered k.prev ∧
    readyOf k0.prev = [([], f)] ∧ readyOf m = [([], f')] ∧ f.point = p ∧ f'.point = q ∧ f.act = f'.act ∧
    Way c secondCaseDerives (returnedBy k f.act) (SPt.of p) (reading k0 f) (valuation k0 f) (SPt.of q) b w ∧
    stateAt c secondCaseDerives (SPt.of q) = some st ∧
    (∀ r ∈ namesOf st, b.place r = (reading (SecondCaseWalk.advance c k m) f').place r ∧
      ∀ x, b.place r = some x →
        b.store.get? x = (reading (SecondCaseWalk.advance c k m) f').store.get? x) ∧
    CoversUnder secondCaseStateSetting st (reading (SecondCaseWalk.advance c k m) f')
      (placed w (reading (SecondCaseWalk.advance c k m) f'))

/-- The row at `p` returns, and an end of the symbolic code the edges from `p`
lead to names the value it returns. -/
def Ends (c : Code2) (p : SourcePt) : Prop :=
  ∃ (k : FactsCarry) (f : Frame SourcePt) (x : ExitPoint secondCaseStateSetting)
    (b : ArrivalAt secondCaseStateSetting) (w : SValuation) (st : State secondCaseStateSetting) (v : Owned),
    After c (start c) k ∧ readyOf k.prev = [([], f)] ∧ f.point = p ∧ x ∈ c.exits ∧
    { x.point with tag := "" } = SPt.of p ∧ rowReturns k f = some v ∧
    Way c secondCaseDerives (returnedBy k f.act) (SPt.of p) (reading k f) (valuation k f) x.point b w ∧
    stateAt c secondCaseDerives x.point = some st ∧
    contentIn (evalAll secondCaseStateSetting w st) (st.canon x.value) = some (.owned v)

def Taken (c : Code2) : Step → Prop
  | (p, some q) => GoesOn c p q
  | (p, none) => Ends c p

def goesOnB (c : Code2) (k0 k : FactsCarry) (m : Machine SourcePt) (f f' : Frame SourcePt) : Bool :=
  let k' := SecondCaseWalk.advance c k m
  (reach c secondCaseDerives (returnedBy k f.act) ((calleeOf k f.act).map fun _ => k.prev.store) (valuation k' f')
      (SPt.of f.point) (reading k0 f) (valuation k0 f) 6 (SPt.of f'.point)).any fun x =>
    (stateAt c secondCaseDerives (SPt.of f'.point)).any fun st =>
      ((namesOf st).all fun r => decide (x.1.place r = (reading k' f').place r) &&
        (x.1.place r).all fun p => sameHeld (x.1.store.get? p) ((reading k' f').store.get? p)) &&
      coversB st (reading k' f') x.2

def endsB (c : Code2) (k : FactsCarry) (f : Frame SourcePt) (v : Owned) : Bool :=
  c.exits.any fun x => decide ({ x.point with tag := "" } = SPt.of f.point) &&
    (reach c secondCaseDerives (returnedBy k f.act) none (valuation k f) (SPt.of f.point) (reading k f)
        (valuation k f) 6 x.point).any fun y =>
      (stateAt c secondCaseDerives x.point).any fun st =>
        sameHeld (contentIn (evalAll secondCaseStateSetting y.2 st) (st.canon x.value)) (some (.owned v))

/-- The frame that runs a row next, where the machine has one strand. -/
def atPoint (m : Machine SourcePt) : Option (Frame SourcePt) :=
  match readyOf m with
  | [([], f)] => some f
  | _ => none

theorem atPoint_ready {m : Machine SourcePt} {f : Frame SourcePt} (h : atPoint m = some f) :
    readyOf m = [([], f)] := by
  unfold atPoint at h
  split at h
  · rename_i e
    cases h
    exact e
  · cases h

/-- The return of the row at `k`, where it returns. -/
def returnsAt (c : Code2) (k : FactsCarry) : List (Step × Bool) :=
  ((atPoint k.prev).bind fun f => (rowReturns k f).map fun v => ((f.point, none), endsB c k f v)).toList

/-- The step from `k` to `m`, from where the activation it reaches was last at
a point. -/
def goesOnAt (c : Code2) (lasts : List (ActId × FactsCarry)) (k : FactsCarry) (m : Machine SourcePt) :
    List (Step × Bool) :=
  ((atPoint m).bind fun f' => (lasts.lookup f'.act).bind fun k0 => (atPoint k0.prev).map fun f =>
    ((f.point, some f'.point), decide (f.act = f'.act) && goesOnB c k0 k m f f')).toList

/-- Where each activation was last at a point, `k` counted. -/
def lastsAt (lasts : List (ActId × FactsCarry)) (k : FactsCarry) : List (ActId × FactsCarry) :=
  ((atPoint k.prev).map fun f => (f.act, k)).toList ++ lasts

/-- The steps of the run from `k`, each with whether it is its symbolic step. -/
def steps (c : Code2) : Nat → FactsCarry → List (ActId × FactsCarry) → List (Step × Bool)
  | 0, _, _ => []
  | n + 1, k, lasts =>
    returnsAt c k ++
      match nextMachines secondCaseCode ({} : Env).unordered k.prev with
      | [m] => goesOnAt c (lastsAt lasts k) k m ++ steps c n (SecondCaseWalk.advance c k m) (lastsAt lasts k)
      | _ => []

theorem lookup_mem {α β : Type} [BEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → ∃ a', (a', b) ∈ l
  | [], h => by simp at h
  | (x, y) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · cases h
      exact ⟨x, List.mem_cons_self⟩
    · obtain ⟨a', ha⟩ := lookup_mem h
      exact ⟨a', List.mem_cons_of_mem _ ha⟩

theorem noConstants (x : String) : secondCaseStateSetting.constant x = none := rfl

theorem goesOnB_sound {c : Code2} {k0 k : FactsCarry} {m : Machine SourcePt} {f f' : Frame SourcePt}
    (at0 : After c (start c) k0) (later : After c k0 k)
    (next : m ∈ nextMachines secondCaseCode ({} : Env).unordered k.prev) (ready : readyOf k0.prev = [([], f)])
    (ready' : readyOf m = [([], f')]) (act : f.act = f'.act) (h : goesOnB c k0 k m f f' = true) :
    GoesOn c f.point f'.point := by
  simp only [goesOnB, Option.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨x, hx, st, hst, roots, cov⟩ := h
  refine ⟨k0, k, m, f, f', x.1, x.2, st, at0, later, next, ready, ready', rfl, rfl, act,
    reach_sound noConstants hx, hst, fun r hr => ?_, coversB_sound cov⟩
  have e := List.all_eq_true.mp roots r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  refine ⟨e.1, fun p hp => ?_⟩
  have e2 := e.2
  rw [hp, Option.all_some] at e2
  exact sameHeld_eq e2

theorem endsB_sound {c : Code2} {k : FactsCarry} {f : Frame SourcePt} {v : Owned} (at_ : After c (start c) k)
    (ready : readyOf k.prev = [([], f)]) (returns : rowReturns k f = some v) (h : endsB c k f v = true) :
    Ends c f.point := by
  simp only [endsB, List.any_eq_true, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, point, y, hy, st, hst, value⟩ := h
  exact ⟨k, f, x, y.1, y.2, st, v, at_, ready, rfl, hx, point, returns, reach_sound noConstants hy, hst,
    sameHeld_eq value⟩

/-- Each step the run passes is its symbolic step. -/
theorem steps_taken {c : Code2} :
    ∀ (n : Nat) (k : FactsCarry) (lasts : List (ActId × FactsCarry)), After c (start c) k →
      (∀ x ∈ lasts, After c (start c) x.2 ∧ After c x.2 k) →
      ∀ s : Step, (s, true) ∈ steps c n k lasts → Taken c s
  | 0, _, _, _, _, _, h => by simp [steps] at h
  | n + 1, k, lasts, at_, before, s, h => by
    rw [steps] at h
    have before' : ∀ x ∈ lastsAt lasts k, After c (start c) x.2 ∧ After c x.2 k := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hx
        obtain ⟨_, _, rfl⟩ := hx
        exact ⟨at_, .refl k⟩
      · exact before x hx
    rcases List.mem_append.mp h with h | h
    · simp only [returnsAt, Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨f, ready, v, returns, rfl, ok⟩ := h
      exact endsB_sound at_ (atPoint_ready ready) returns ok
    · split at h
      · rename_i m next
        have next' : m ∈ nextMachines secondCaseCode ({} : Env).unordered k.prev := by
          rw [next]
          exact List.mem_singleton.mpr rfl
        rcases List.mem_append.mp h with h | h
        · simp only [goesOnAt, Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
            Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨f', ready', k0, found, f, ready, rfl, act, ok⟩ := h
          obtain ⟨_, hk⟩ := lookup_mem found
          obtain ⟨at0, later⟩ := before' _ hk
          exact goesOnB_sound at0 later next' (atPoint_ready ready) (atPoint_ready ready') act ok
        · exact steps_taken n _ _ (.step _ k m at_ next')
            (fun x hx => ⟨(before' x hx).1, .step _ k m (before' x hx).2 next'⟩) s h
      · cases h

/-! ## Every statement of the program -/

def rows : List (Step × Bool) := steps secondCaseSym 86 (start secondCaseSym) []

/-- The statements the run executes, each by its text, its function and its
position: every kind the program has. -/
def statements : List (String × String × SPos) := [
  ("for (i in 0_u64..count)", "fill", [0]),
  ("let v = base +wrap i;", "fill", [0, 0, 0]),
  ("set values^[i] = v;", "fill", [0, 0, 1]),
  ("return unit;", "fill", [1]),
  ("let sum = 0_u64;", "total", [0]),
  ("for (i in 0_u64..4_u64)", "total", [1]),
  ("let v = values^[i];", "total", [1, 0, 0]),
  ("set sum = sum +wrap v;", "total", [1, 0, 1]),
  ("return sum;", "total", [2]),
  ("let values = array_filled::<u64, 4>(value: 0_u64);", "main", [0]),
  ("fill(values: &values, count: 4_u64, base: 3_u64);", "main", [1]),
  ("let sum = total(values: &values);", "main", [2]),
  ("if sum == 18_u64", "main", [3]),
  ("return exit_status(code: 0_u8);", "main", [3, 0, 0])]

/-- The run ends within the steps taken, every step it passes is its symbolic
step, and each statement is among them. -/
theorem rows_pass :
    (rows.all (·.2) && statements.all fun x => rows.any fun s => s.1.1.fn == x.2.1 && s.1.1.pos == x.2.2) = true := by
  decide +kernel

/-- Each statement of the second program has a step of the run that is the
symbolic step of its edge. -/
theorem statements_taken : ∀ x ∈ statements, ∃ s : Step, s.1.fn = x.2.1 ∧ s.1.pos = x.2.2 ∧
    Taken secondCaseSym s := by
  intro x hx
  obtain ⟨all, each⟩ := Bool.and_eq_true_iff.mp rows_pass
  obtain ⟨⟨s, ok⟩, hs, at_⟩ := List.any_eq_true.mp (List.all_eq_true.mp each x hx)
  simp only [Bool.and_eq_true, beq_iff_eq] at at_
  obtain rfl : ok = true := List.all_eq_true.mp all _ hs
  exact ⟨s, at_.1, at_.2, steps_taken 86 _ [] (.refl _) (fun _ h => by cases h) s hs⟩

/-! ## The control: another operation -/

/-- The symbolic code of the program with `sum -wrap v` for `sum +wrap v`. -/
def otherSym : Code2 :=
  secondCaseSymOf (readSource (.node "program" (judgedItems (linesBytes
    (secondCaseLines.map fun l => if l == "    set sum = sum +wrap v;" then "    set sum = sum -wrap v;" else l)))))

/-- The statements some step of which is not its symbolic step. -/
def failing (c : Code2) : List (String × SPos) :=
  ((steps c 86 (start c) []).filterMap fun s => if s.2 then none else some (s.1.1.fn, s.1.1.pos)).eraseDups

#guard (steps secondCaseSym 87 (start secondCaseSym) []).length == rows.length
#guard failing secondCaseSym == []
#guard failing otherSym == [("total", [1, 0, 1])]

end StatementInstances
