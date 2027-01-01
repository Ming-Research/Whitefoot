module

public import Whitefoot.OwnProofs.TargetIdentities

/-! # One valuation for the capture equalities of all execution prefixes -/

@[expose] public section

namespace Kernel.ArrivalValues.Histories

variable {P : Type}

/-- The exact obstruction once demands include transported values.
The empty case uses the same default at both ends of any equality. -/
theorem assignment (need : Machine P → Frame P → Sym → Nat → Prop) :
    (∃ v : Machine P → Frame P → Valuation,
      (∀ m f i n, need m f i n → v m f i = n) ∧
      (∀ m f i m' f' i', (∀ n, need m f i n ↔ need m' f' i' n) → v m f i = v m' f' i')) ↔
    ∀ m f i n k, need m f i n → need m f i k → n = k := by
  classical
  constructor
  · rintro ⟨v, applies, _⟩ m f i n k hn hk
    exact (applies m f i n hn).symm.trans (applies m f i k hk)
  · intro unique
    let pick (d : Nat → Prop) := if h : ∃ n, d n then Classical.choose h else 0
    refine ⟨fun m f i => pick (need m f i), ?_, ?_⟩
    · intro m f i n hn
      have ex : ∃ k, need m f i k := ⟨n, hn⟩
      change pick (need m f i) = n
      simp only [pick, dite_eq_left ex]
      exact unique m f i _ n (Classical.choose_spec ex) hn
    · intro m f i m' f' i' same
      exact congrArg pick (funext fun n => propext (same n))

abbrev Demand (P : Type) := Machine P → Frame P → Sym → Nat → Prop
abbrev Links (P : Type) := Machine P → Frame P → Machine P → Frame P → Sym → Prop

/-- A finite chain can cross a common successor backwards and then
continue down a different history. No choice of predecessor is made. -/
inductive Closed (link : Links P) (need : Demand P) : Machine P → Frame P → Sym → Nat → Prop where
  | direct {m f i n} : need m f i n → Closed link need m f i n
  | forward {m f u g i n} : link m f u g i → Closed link need m f i n → Closed link need u g i n
  | backward {m f u g i n} : link m f u g i → Closed link need u g i n → Closed link need m f i n

def Compatible (link : Links P) (need : Demand P) : Prop :=
  ∀ m f i n k, Closed link need m f i n → Closed link need m f i k → n = k

theorem solve {link : Links P} {need : Demand P} (unique : Compatible link need) :
    ∃ v : Machine P → Frame P → Valuation,
      (∀ m f i n, Closed link need m f i n → v m f i = n) ∧
      (∀ m f u g i, link m f u g i → v u g i = v m f i) ∧
      (∀ m f i, (∀ n, ¬ Closed link need m f i n) → v m f i = 0) := by
  classical
  obtain ⟨w, hits, same⟩ := (assignment (Closed link need)).mpr unique
  let pick (d : Nat → Prop) (n : Nat) := if ∃ k, d k then n else 0
  refine ⟨fun m f i => pick (Closed link need m f i) (w m f i), ?_, ?_, ?_⟩
  · intro m f i n h
    have ex : ∃ k, Closed link need m f i k := ⟨n, h⟩
    simp only [pick, ex, ↓reduceIte, hits m f i n h]
  · intro m f u g i edge
    have eq : ∀ n, Closed link need u g i n ↔ Closed link need m f i n :=
      fun _ => ⟨.backward edge, .forward edge⟩
    change pick (Closed link need u g i) (w u g i) = pick (Closed link need m f i) (w m f i)
    rw [same u g i m f i eq, show Closed link need u g i = Closed link need m f i from
      funext fun n => propext (eq n)]
  · intro m f i empty
    have no : ¬ ∃ n, Closed link need m f i n := fun ⟨n, h⟩ => empty n h
    simp [pick, no]

theorem necessary {link : Links P} {need : Demand P} (v : Machine P → Frame P → Valuation)
    (hits : ∀ m f i n, need m f i n → v m f i = n)
    (same : ∀ m f u g i, link m f u g i → v u g i = v m f i) : Compatible link need := by
  have through : ∀ m f i n, Closed link need m f i n → v m f i = n := by
    intro m f i n h
    induction h with
    | direct h => exact hits _ _ _ _ h
    | forward e _ ih => exact (same _ _ _ _ _ e).trans ih
    | backward e _ ih => exact (same _ _ _ _ _ e).symm.trans ih
  exact fun m f i n k h h' => (through m f i n h).symm.trans (through m f i k h')

variable {C T : Type} [Code C P] [PointReading P] [DecidableEq T]

/-- The common premises of the three clauses of CapturesKeptOn. -/
structure Edge (R : Realized C P T) (m : Machine P) (f : Frame P) (u : Machine P) (g : Frame P)
    (st next : Strand P) : Prop where
  reached : Reaches R.code R.env (Machine.start R.code) m
  ordered : NoneTaken u
  step : ∃ src, src ≠ .terminate ∧ stepAt R.code R.env m src = some u
  fromStrand : ∃ t, m.strand? t = some st
  speaker : f ∈ speakers st.frames
  toStrand : ∃ t, u.strand? t = some next
  activation : g.readAct = f.readAct

structure Landing (R : Realized C P T) (m : Machine P) (f : Frame P) (u : Machine P) (g : Frame P)
    (next : Strand P) (rb : List String) (a : AState T) : Prop where
  arrives : ∃ st, Edge R m f u g st next ∧
    ((∃ rest, speakers next.frames = g :: rest) ∨
      ∃ rest h tail, speakers st.frames = f :: rest ∧ speakers next.frames = h :: tail ∧ g ∈ tail)
  node : ∃ fn j b, R.nodeOf.stateNode g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
    (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) ∧ rb = reboundAt b j

/-- Include all candidates, even if the location selected on this
arrival is different. Only dependencies exempt keyed symbols. -/
def Retained (rb : List String) (a : AState T) (i : Sym) : Prop :=
  ∃ h ∈ a.holders, h.invalid = none ∧ h.name ∉ rb ∧
    ((∃ l ∈ h.targets, i ∈ l.syms) ∨ ∃ d ∈ h.dependencies, i ∈ d.selector.syms ∧ i.keyed = false)

def links (R : Realized C P T) : Links P := fun m f u g i =>
  (∃ st next, Edge R m f u g st next ∧ ∃ h rest k tail,
    speakers st.frames = h :: rest ∧ f ∈ rest ∧ speakers next.frames = k :: tail ∧ g ∈ tail) ∨
  ∃ next rb a, Landing R m f u g next rb a ∧ Retained rb a i

/-- One location witnesses selection and, when required, its layout.
Only its actual known path is used to constrain numerical inputs. -/
def Renewal (R : Realized C P T) (need : Demand P) : Prop :=
  ∀ m f u g next rb a, Landing R m f u g next rb a →
    ∀ h ∈ a.holders, h.invalid = none → h.name ∈ rb →
      (∃ w, holderSelected R.tc w u.store g.readAct h = true) →
      ∃ w l held ts, u.store.root? (.binding g.readAct h.name) = some held ∧
        held.targets = some ts ∧ l ∈ h.targets ∧ locHolds R.tc w u.store g.readAct l ts held.base = true ∧
        (∀ i ∈ l.known.steps.flatMap StepR.syms, need u g i (w i)) ∧
        let rt := stackRootTy R.prog R.nodeOf (readFrames R.nodeOf next.frames) u.store
        (∃ v, holderLocated R.tc v u.store rt g.readAct h = true) →
          l.knownTyped R.tc w u.store rt g.readAct = true

theorem jointCaptures {R : Realized C P T} {need : Demand P}
    (unique : Compatible (links R) need) (renew : Renewal R need) :
    ∃ v : Machine P → Frame P → Valuation,
      (∀ m f i n, need m f i n → v m f i = n) ∧
      (∀ m f i, (∀ n, ¬ Closed (links R) need m f i n) → v m f i = 0) ∧
      CapturesKept R.code R.env R.tc R.pr R.prog R.nodeOf v := by
  obtain ⟨v, hits, same, empty⟩ := solve unique
  refine ⟨v, fun m f i n h => hits m f i n (.direct h), empty, ?_⟩
  intro m u src t t' st next f g reached ordered live step old speaker new act
  have edge : Edge R m f u g st next :=
    ⟨reached, ordered, ⟨src, live, step⟩, ⟨t, old⟩, speaker, ⟨t', new⟩, act⟩
  let rt := stackRootTy R.prog R.nodeOf (readFrames R.nodeOf next.frames) u.store
  have landing : ∀ rb a, Landing R m f u g next rb a →
      CapturesCarried R.tc rb a (v m f) (v u g) u.store g.readAct ∧
      HeaderLayouts R.tc rb a (v u g) u.store rt g.readAct := by
    intro rb a arrived
    have keep : ∀ i, Retained rb a i → v u g i = v m f i :=
      fun i held => same m f u g i (.inr ⟨next, rb, a, arrived, held⟩)
    constructor
    · intro h mem valid
      constructor
      · intro reb ex
        obtain ⟨w, l, held, ts, got, targets, member, holds, needed, _⟩ :=
          renew m f u g next rb a arrived h mem valid reb ex
        simp only [holderSelected, got, targets]
        exact List.any_eq_true.mpr ⟨l, member, (locHolds_congr l _ _
          (fun i hi => hits u g i (w i) (.direct (needed i hi)))).trans holds⟩
      · intro fixed
        exact ⟨fun l hl i hi => keep i ⟨h, mem, valid, fixed, .inl ⟨l, hl, hi⟩⟩,
          fun d hd i hi plain => keep i ⟨h, mem, valid, fixed, .inr ⟨d, hd, hi, plain⟩⟩⟩
    · intro h mem valid reb located
      have ex : ∃ w, holderSelected R.tc w u.store g.readAct h = true := by
        obtain ⟨w, found⟩ := located
        refine ⟨w, ?_⟩
        unfold holderLocated at found
        unfold holderSelected
        cases got : u.store.root? (.binding g.readAct h.name) with
        | none => simp [got] at found
        | some held =>
          cases targets : held.targets with
          | none => simp [got, targets] at found
          | some ts =>
            simp only [got, targets] at found
            simp only [targets]
            obtain ⟨l, member, ok⟩ := List.any_eq_true.mp found
            exact List.any_eq_true.mpr ⟨l, member, (Bool.and_eq_true_iff.mp ok).1⟩
      obtain ⟨w, l, held, ts, got, targets, member, holds, needed, typed⟩ :=
        renew m f u g next rb a arrived h mem valid reb ex
      simp only [holderLocated, got, targets]
      have agree : ∀ i ∈ l.known.steps.flatMap StepR.syms, v u g i = w i :=
        fun i hi => hits u g i (w i) (.direct (needed i hi))
      refine List.any_eq_true.mpr ⟨l, member, Bool.and_eq_true_iff.mpr
        ⟨(locHolds_congr l _ _ agree).trans holds, ?_⟩⟩
      unfold Loc.knownTyped
      rw [TargetIdentities.bases_congr _ _ agree]
      exact typed located
  refine ⟨?_, ?_, ?_⟩
  · intro rest top fn j b a node body input
    exact landing _ a ⟨⟨st, edge, .inl ⟨rest, top⟩⟩, ⟨fn, j, b, node, body, input, rfl⟩⟩
  · intro rest h tail top head below fn j b a node body input
    exact landing _ a ⟨⟨st, edge, .inr ⟨rest, h, tail, top, head, below⟩⟩,
      ⟨fn, j, b, node, body, input, rfl⟩⟩
  · intro h rest k tail top prior head below
    exact funext fun i => same m f u g i (.inl ⟨st, next, edge, h, rest, k, tail, top, prior, head, below⟩)

#print axioms jointCaptures

end Kernel.ArrivalValues.Histories
