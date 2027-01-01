module

public import Whitefoot.ArrivalRows
public import Whitefoot.OwnProofs.ExitHistory
public import Whitefoot.OwnProofs.MemberReading
public import Whitefoot.OwnProofs.TargetIdentities
public import Whitefoot.OwnProofs.CaptureOther
public import Whitefoot.OwnProofs.StepSharesWaits
public import Whitefoot.ConcurrencyProof.StrandOrigins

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

variable {R : Realized C P T} {v : Machine P → Frame P → Valuation}

private theorem atLanding (kept : CapturesKept R.code R.env R.tc R.pr R.prog R.nodeOf v)
    {m f u g next rb a} (land : Landing R m f u g next rb a) :
    CapturesCarried R.tc rb a (v m f) (v u g) u.store g.readAct ∧
    HeaderLayouts R.tc rb a (v u g) u.store
      (stackRootTy R.prog R.nodeOf (readFrames R.nodeOf next.frames) u.store) g.readAct := by
  obtain ⟨⟨st, edge, position⟩, fn, j, b, node, body, input, rfl⟩ := land
  obtain ⟨src, live, step⟩ := edge.step
  obtain ⟨t, old⟩ := edge.fromStrand
  obtain ⟨t', new⟩ := edge.toStrand
  have both := kept m u src t t' st next f g edge.reached edge.ordered live step old
    edge.speaker new edge.activation
  rcases position with ⟨tail, top⟩ | ⟨rest, h, tail, top, head, below⟩
  · exact both.1 tail top fn j b a node body input
  · exact both.2.1 rest h tail top head below fn j b a node body input

/-- Every equality propagated by links is mandatory under the original
judgment. In particular no equality is imposed merely by activation id. -/
theorem respectsLinks (kept : CapturesKept R.code R.env R.tc R.pr R.prog R.nodeOf v) :
    ∀ m f u g i, links R m f u g i → v u g i = v m f i := by
  intro m f u g i link
  rcases link with ⟨st, next, edge, h, rest, k, tail, top, prior, head, below⟩ |
    ⟨next, rb, a, land, holder, mem, valid, fixed, sym⟩
  · obtain ⟨src, live, step⟩ := edge.step
    obtain ⟨t, old⟩ := edge.fromStrand
    obtain ⟨t', new⟩ := edge.toStrand
    have eq := (kept m u src t t' st next f g edge.reached edge.ordered live step old
      edge.speaker new edge.activation).2.2 h rest k tail top prior head below
    exact congrFun eq i
  · have eq := ((atLanding kept land).1 holder mem valid).2 fixed
    rcases sym with ⟨l, hl, hi⟩ | ⟨d, hd, hi, plain⟩
    · exact eq.1 l hl i hi
    · exact eq.2 d hd i hi plain

/-- Extend direct observations only at the known paths of rebound holders.
A successful layout supplies both a location and its typing. -/
private def extra (R : Realized C P T) (v : Machine P → Frame P → Valuation) : Demand P :=
  fun u g i n => v u g i = n ∧ ∃ m f next rb a, Landing R m f u g next rb a ∧
    ∃ h ∈ a.holders, h.invalid = none ∧ h.name ∈ rb ∧
      ∃ l ∈ h.targets, i ∈ l.known.steps.flatMap StepR.syms

private theorem renewalOfKept (kept : CapturesKept R.code R.env R.tc R.pr R.prog R.nodeOf v)
    {need : Demand P} (add : ∀ m f i n, extra R v m f i n → need m f i n) : Renewal R need := by
  intro m f u g next rb a land h mem valid reb ex
  obtain ⟨carry, layout⟩ := atLanding kept land
  have selected := (carry h mem valid).1 reb ex
  have typed := layout h mem valid reb
  let rt := stackRootTy R.prog R.nodeOf (readFrames R.nodeOf next.frames) u.store
  have inputs (l : Loc T) (member : l ∈ h.targets) (i : Sym)
      (hi : i ∈ l.known.steps.flatMap StepR.syms) : need u g i (v u g i) :=
    add _ _ _ _ ⟨rfl, m, f, next, rb, a, land, h, mem, valid, reb, l, member, hi⟩
  unfold holderSelected at selected
  cases got : u.store.root? (.binding g.readAct h.name) with
  | none => simp [got] at selected
  | some held =>
    cases targets : held.targets with
    | none => simp [got, targets] at selected
    | some ts =>
      by_cases has : ∃ w, holderLocated R.tc w u.store rt g.readAct h = true
      · have found := typed has
        simp only [holderLocated, got, targets] at found
        obtain ⟨l, member, ok⟩ := List.any_eq_true.mp found
        obtain ⟨holds, fits⟩ := Bool.and_eq_true_iff.mp ok
        exact ⟨v u g, l, held, ts, rfl, targets, member, holds, inputs l member, fun _ => fits⟩
      · simp only [got, targets] at selected
        obtain ⟨l, member, holds⟩ := List.any_eq_true.mp selected
        exact ⟨v u g, l, held, ts, rfl, targets, member, holds, inputs l member,
          fun found => (has found).elim⟩

/-- Exact criterion for the capture component with given direct observations.
The extra demands allow one coherent path per renewal, including its layout.
Proving compatibility for the observations of a program remains separate. -/
theorem captures_iff (R : Realized C P T) (direct : Demand P) :
    (∃ val : Machine P → Frame P → Valuation,
      (∀ m f i n, direct m f i n → val m f i = n) ∧
      CapturesKept R.code R.env R.tc R.pr R.prog R.nodeOf val) ↔
    ∃ need : Demand P, (∀ m f i n, direct m f i n → need m f i n) ∧
      Compatible (links R) need ∧ Renewal R need := by
  constructor
  · rintro ⟨val, hits, kept⟩
    refine ⟨fun m f i n => direct m f i n ∨ extra R val m f i n,
      fun _ _ _ _ h => .inl h, necessary val ?_ (respectsLinks (R := R) kept),
      renewalOfKept (R := R) kept (fun _ _ _ _ h => .inr h)⟩
    intro m f i n h
    exact h.elim (hits m f i n) And.left
  · rintro ⟨need, add, unique, renew⟩
    obtain ⟨val, hits, _, kept⟩ := jointCaptures unique renew
    exact ⟨val, fun m f i n h => hits m f i n (add m f i n h), kept⟩

#print axioms captures_iff

section Range

variable {T : Type} {tc : TypeCells T} {st : Store} {act : ActId}
  {p : RPlace T} {t : T} {lo hi : Sym} {ts : List Place} {base : Option RunBase}

/-- The offset from which the final range counts its two endpoints. -/
def origin : Sel → Option Nat
  | .one _ => some 0
  | .elems b _ => b.start

/-- The last range recovers both relative endpoints even when it is
empty. A re-slice needs the origin of the actual parent selection. -/
theorem rangeInputs {v : Valuation} {parent : Sel} {n : Nat}
    (before : concretize tc v st act p = some parent) (start : origin parent = some n)
    (holds : locHolds tc v st act (.path (p.extend [.range t lo hi])) ts base = true) :
    base.bind RunBase.start = some (n + v lo) ∧ v hi = v lo + ts.length := by
  obtain ⟨selected, bounds⟩ := Bool.and_eq_true_iff.mp holds
  obtain ⟨bounded, shaped⟩ := Bool.and_eq_true_iff.mp bounds
  let q := p.extend [.range t lo hi]
  have mem : p.steps.length ∈ List.range q.steps.length := List.mem_range.mpr (by simp [q, RPlace.extend])
  have last : q.steps[p.steps.length]? = some (.range t lo hi) := by
    change (p.steps ++ [.range t lo hi])[p.steps.length]? = _
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have take : q.take p.steps.length = p := by simp [q, RPlace.take, RPlace.extend]
  change shapedAlong tc v st act q = true at shaped
  have sh := List.all_eq_true.mp shaped _ mem
  simp only [last, take, before, Option.all_some, Sel.stepShaped, Bool.and_eq_true,
    decide_eq_true_eq] at sh
  have order : v lo ≤ v hi := sh.2
  have walk : concretize tc v st act q = selStep tc v st parent (.range t lo hi) := by
    have eq : concretize tc v st act q = (concretize tc v st act p).bind
        (fun z => selStep tc v st z (.range t lo hi)) := by
      simp [q, concretize, RPlace.extend, List.foldl_append]
    simp only [eq, before, Option.bind_some]
  change locSelects tc v st act (.path q) ts base = true at selected
  simp only [locSelects, walk] at selected
  have finish (b : RunBase) (es : List Place) (pos : b.start = some (n + v lo))
      (len : es.length = v hi - v lo)
      (ok : (Sel.elems b es).matchesCapture q.steps ts base = true) :
      base.bind RunBase.start = some (n + v lo) ∧ v hi = v lo + ts.length := by
    simp [Sel.matchesCapture, q, RPlace.extend, StepR.isPage] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨pos, by omega⟩
  cases parent with
  | one x =>
    have zero : 0 = n := by simpa [origin] using start
    cases desc : descriptor st x with
    | none => simp [selStep, desc] at selected
    | some d =>
      obtain ⟨_, head, cap⟩ := d
      simp only [selStep, desc, Option.map_some] at selected
      exact finish (x.run.advance (v lo))
        (slotPlaces (tc.subscript t) x head cap (offsets (v lo) (v hi)))
        (by simp [RunBase.advance, Place.run, ← zero])
        (by simp [slotPlaces, offsets]) selected
  | elems b es =>
    have pos : b.start = some n := start
    have plain : b.keyed = false := by simp [RunBase.keyed, pos]
    have limit : v hi ≤ es.length := by
      change boundedIn (fun a => a.holds tc v st act) q = true at bounded
      have atLast := List.all_eq_true.mp bounded _ mem
      simpa only [last, take, Query.holds, lenOf, before, decide_eq_true_eq] using atLast
    simp only [selStep, plain, Bool.false_eq_true, ite_false] at selected
    exact finish (b.advance (v lo)) ((es.drop (v lo)).take (v hi - v lo))
      (by simp [RunBase.advance, pos])
      (by rw [List.length_take, List.length_drop]; omega) selected

/-- Joining at a stored reference fixes the two readings whenever the
parents have the same origin. The prefix paths may differ. -/
theorem rangeAgreement {w v : Valuation} {left right : Sel} {n : Nat} {p' : RPlace T}
    (l : concretize tc v st act p = some left) (r : concretize tc w st act p' = some right)
    (sl : origin left = some n) (sr : origin right = some n)
    (hl : locHolds tc v st act (.path (p.extend [.range t lo hi])) ts base = true)
    (hr : locHolds tc w st act (.path (p'.extend [.range t lo hi])) ts base = true) :
    v lo = w lo ∧ v hi = w hi := by
  obtain ⟨a, b⟩ := rangeInputs l sl hl
  obtain ⟨c, d⟩ := rangeInputs r sr hr
  have eq := Option.some.inj (a.symm.trans c)
  omega

#print axioms rangeAgreement

/-- Endpoint readings for one binding. The parent path may vary between
histories, but its absolute origin must be the same. -/
def rangeDemand (tc : TypeCells T) (name : String) (n : Nat) (lo hi : Sym) : Demand P :=
  fun m f i k => ∃ (v : Valuation) (p : RPlace T) (parent : Sel) (t : T) (held : Held) (ts : List Place),
    m.store.root? (.binding f.readAct name) = some held ∧
    held.targets = some ts ∧
    concretize tc v m.store f.readAct p = some parent ∧ origin parent = some n ∧
    locHolds tc v m.store f.readAct (.path (p.extend [.range t lo hi])) ts held.base = true ∧
    (i = lo ∨ i = hi) ∧ k = v i

/-- The numerical constraints use only the absolute start and length.
Owned fields may differ on the two sides of a transport edge. -/
theorem rangeInfoCompatible {link : Links P} (tc : TypeCells T) (name : String) (n : Nat)
    (lo hi : Sym) (kept : ∀ m f u g i, link m f u g i →
      rangeInfo (m.store.root? (.binding f.readAct name)) =
        rangeInfo (u.store.root? (.binding g.readAct name))) :
    Compatible link (rangeDemand tc name n lo hi) := by
  classical
  let read (info : Nat × Nat) (i : Sym) :=
    let lower := info.1 - n
    if i = lo then lower else lower + info.2
  let val : Machine P → Frame P → Valuation := fun m f i =>
    ((rangeInfo (m.store.root? (.binding f.readAct name))).map (fun h => read h i)).getD 0
  apply necessary val
  · rintro m f i k ⟨v, p, parent, t, held, ts, got, targets, before, start, holds, which, rfl⟩
    obtain ⟨pos, len⟩ := rangeInputs before start holds
    have info : rangeInfo (m.store.root? (.binding f.readAct name)) = some (n + v lo, ts.length) := by
      simp only [rangeInfo, got, Option.bind_some, pos, targets, Option.getD_some, Option.map_some]
    simp only [val, info, Option.map_some, Option.getD_some, read]
    by_cases eq : i = lo
    · rw [ite_eq_left eq, eq]
      omega
    · rw [ite_eq_right eq, which.resolve_left eq]
      omega
  · intro m f u g i edge
    simp only [val, kept m f u g i edge]

/-- A preserved binding gives a common reading through every forward
and backward step. This includes two incoming edges with a shared end.
The two symbols may coincide, in which case the range has length zero. -/
theorem rangeCompatible {link : Links P} (tc : TypeCells T) (name : String) (n : Nat)
    (lo hi : Sym) (kept : ∀ m f u g i, link m f u g i →
      m.store.root? (.binding f.readAct name) = u.store.root? (.binding g.readAct name)) :
    Compatible link (rangeDemand tc name n lo hi) := by
  exact rangeInfoCompatible tc name n lo hi fun m f u g i edge =>
    congrArg rangeInfo (kept m f u g i edge)

#print axioms rangeCompatible

end Range

/-- Both waiting and retained-symbol equalities use the same activation
at the two ends, including a member speaking for an enclosing frame. -/
theorem links_activation {m f u g i} (h : links R m f u g i) : g.readAct = f.readAct := by
  rcases h with ⟨_, _, edge, _⟩ | ⟨_, _, _, landing, _⟩
  · exact edge.activation
  · obtain ⟨_, edge, _⟩ := landing.arrives
    exact edge.activation

/-- A step of another strand with the activation on the source stack. -/
def OtherTurn (run : SeqRun C P T) (m : Machine P) (f : Frame P) (u : Machine P) : Prop :=
  run.Reached m ∧ run.Arrival m ∧ m.ended = none ∧
    ∃ src s y k, stepAt run.code run.env m src = some u ∧ run.Goes m src u ∧
      m.strand? s = some y ∧ k ∈ y.frames ∧ k.act = f.readAct ∧ src.concerns ≠ s

def otherLinks (run : SeqRun C P T) : Links P := fun m f u g i =>
  links run.toRealized m f u g i ∧ OtherTurn run m f u

theorem otherBinding {run : SeqRun C P T} {m f u g i} (edge : otherLinks run m f u g i)
    (name : String) :
    m.store.root? (.binding f.readAct name) = u.store.root? (.binding g.readAct name) := by
  obtain ⟨link, reach, arrival, live, src, s, y, k, step, goes, look, mem, act, away⟩ := edge
  have kept := CaptureArrival.other_binding reach arrival live step goes look mem away name
  rw [act] at kept
  rw [links_activation link]
  exact kept.symm

/-- Transport over arbitrarily interleaved other-strand steps, including
backwards through a common successor. Binding preservation follows from
the source stack and the actual turn. -/
theorem otherRanges (run : SeqRun C P T) (name : String) (n : Nat) (lo hi : Sym) :
    Compatible (otherLinks run) (rangeDemand run.tc name n lo hi) := by
  apply rangeCompatible
  exact fun _ _ _ _ _ edge => otherBinding edge name

#print axioms otherRanges

section Waiting

variable {run : SeqRun C P T} {m u : Machine P} {s : StrandId} {y : Strand P}

omit [PointReading P] in
/-- The result slot of a child is declared owned. In particular an
actual join cannot use the reference slot as its destination. -/
theorem joinReference (reach : run.Reached m) (look : m.strand? s = some y)
    (empty : y.pending = []) {ids : List StrandId} {p : P} (mode : y.mode = .joining ids [] p)
    {k : Frame P} {rest : List (Frame P)} (stack : y.frames = k :: rest)
    {name : String} {owner : Frame P} (present : owner ∈ y.frames)
    (slotRef : k.act = owner.act → ∃ fn j b t, run.nodeOf k.point = some (fn, j) ∧
      run.prog[fn]? = some b ∧ b.decl? name = some (t, .ref))
    (step : stepBy run.code run.env m s = some u) :
    u.store.root? (.binding owner.act name) = m.store.root? (.binding owner.act name) := by
  have member : y ∈ m.strands := List.mem_of_find?_eq_some look
  have shape := reached_strands reach.1 reach.2.2.1
  have strand := shape.2.2 y member
  have joins : Strands.Joining run.tc run.prog run.nodeOf m.strands k ids p := by
    rcases strand.mode with h | ⟨g, tail, js, q, frames, h, join⟩ |
        ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h⟩
    · rw [mode] at h; contradiction
    · cases mode.symm.trans h
      cases stack.symm.trans frames
      exact join
    · rw [mode] at h; contradiction
    · rw [mode] at h; contradiction
  obtain ⟨w, e, taken, rfl⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨st, hit, running⟩, more⟩ := stepStrand_next_shape taken
  have eq := Option.some.inj (look.symm.trans hit); subst st
  have done := Hold.joining_done live look running more empty mode taken
  have no := StepShares.joined_frameless reach done look (by rw [stack]; exact List.cons_ne_nil _ _)
  have homes := joins.home reach.2.2.1
  have home := (ExitHistory.frame_ids reach live member owner present).trans (ExitOthers.strand_id look)
  obtain ⟨_, _, _, _, _, _, _, _, results, children⟩ := joins
  change w.store.root? (.binding owner.act name) = _
  refine Hold.joining_same (m₂ := w) live look running more empty mode strand.redirect ?_ ?_ taken
  · intro i hi x hx id d dest
    refine .other fun same => ?_
    have found : Strands.strandAt m.strands i = some x := by
      rw [← id]
      exact strand?_of_nodup shape.1 hx
    rcases results with ⟨_, none⟩ | ⟨slot, child, z, _, list, atChild, target⟩
    · have absent := none i hi
      rw [found] at absent
      simp [dest] at absent
    · obtain rfl : i = child := by rw [list] at hi; exact List.mem_singleton.mp hi
      have eq := Option.some.inj (found.symm.trans atChild); subst z
      obtain ⟨childRecord, atChild, typed⟩ := children _ hi
      have eq := Option.some.inj (found.symm.trans atChild); subst childRecord
      rw [← Option.some.inj (target.symm.trans dest)] at same
      obtain ⟨fn, j, b, t, node, body, decl⟩ := slotRef (Root.binding.inj same).1
      have slotEq : slot = name := (Root.binding.inj same).2
      subst slot
      obtain ⟨_, _, _, _, pos, prog, own, _⟩ := typed name target
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (node.symm.trans pos))
      obtain rfl := Option.some.inj (body.symm.trans prog)
      rw [decl] at own
      cases (Prod.mk.inj (Option.some.inj own)).2
  · intro i hi x same
    have act := (Root.binding.inj same).1
    rw [act] at home
    have eq : i = s := (homes i hi).symm.trans home
    exact no (eq ▸ hi)

/-- Keep the original equalities for other turns, and add atomic guard
observations, acquisition, and both forms of join at a reference slot. -/
def WaitTurn (run : SeqRun C P T) (name : String) (m : Machine P) (f : Frame P) (u : Machine P) : Prop :=
  OtherTurn run m f u ∨ ∃ s y, m.strand? s = some y ∧ y.pending = [] ∧
    stepBy run.code run.env m s = some u ∧
    ((∃ o hd seen p, y.mode = .atomic o hd seen p) ∨
      (run.Reached m ∧ ∃ ids p k rest owner, y.mode = .joining ids [] p ∧
        y.frames = k :: rest ∧ owner ∈ y.frames ∧ owner.act = f.readAct ∧
        (k.act = owner.act → ∃ fn j b t, run.nodeOf k.point = some (fn, j) ∧
          run.prog[fn]? = some b ∧ b.decl? name = some (t, .ref))))

/-- A turn that preserves the named binding, classified from its execution. -/
def BindingTurn (run : SeqRun C P T) (name : String) (m : Machine P) (f : Frame P) (u : Machine P) : Prop :=
  RowTurn run.code run.env m u f.readAct name ∨ HostTurn run.code run.env m u f.readAct name ∨
    WaitTurn run name m f u

/-- The queue can release a binding of its top frame only outside
its valid holders. A close delivers to an owned slot. Neither condition
requires inspecting a suspended caller's declarations. -/
theorem cleanupTurn {f owner : Frame P} {name : String} {head : Pending} {tail : List Pending}
    (reach : run.Reached m) (live : m.ended = none) (look : m.strand? s = some y)
    (step : stepBy run.code run.env m s = some u) (due : y.pending = head :: tail)
    (present : owner ∈ y.frames) (act : owner.act = f.readAct)
    (top : ∀ k rest, y.frames = k :: rest → k.act = owner.act →
      ∃ (fn j : Nat) (b : Body T) (a : AState T) (t : T) (h : Holder T),
        run.nodeOf k.point = some (fn, j) ∧ run.prog[fn]? = some b ∧
        run.stateAt fn j = some a ∧ b.decl? name = some (t, .ref) ∧
        h ∈ a.holders ∧ h.invalid = none ∧ h.name = name) :
    BindingTurn run name m f u := by
  refine .inl ⟨s, y, step, look, .inl ⟨head, tail, due, ?_⟩⟩
  rw [← act]
  have origin := pendingHeadOrigin C P T run m s y head tail reach live look due
  cases head with
  | drop a =>
    rcases origin.1 with gone | rep
    · rw [gone] at present
      cases present
    exact rep.ne owner present
  | release p walk =>
    change p.root ≠ .binding owner.act name
    intro same
    rcases origin with ⟨kind, o, rfl⟩ | ⟨k, rest, stack, x, root, _, _, kept⟩ |
        ⟨_, gone, _⟩ | ⟨a, x, rep, _, root, _⟩
    · cases kind <;> cases same
    · obtain ⟨equal, slot⟩ := Root.binding.inj (root.symm.trans same)
      obtain ⟨fn, j, b, a, _, h, node, body, state, _, mem, valid, named⟩ :=
        top k rest stack equal
      exact ((kept fn j b a node body state).2 h mem valid).1 (named.trans slot.symm)
    · rw [gone] at present
      cases present
    · exact rep.ne owner present (Root.binding.inj (same.symm.trans root)).1
  | endOfLife o receiver =>
    intro q hit same
    rcases origin with absent | ⟨k, rest, d, dest, stack, _, x, tx, _, fn, j, b, place, node, body, own, _⟩
    · rw [absent] at hit
      cases hit
    · have eq := Option.some.inj (hit.symm.trans dest)
      rw [eq, place] at same
      obtain ⟨equal, slot⟩ := Root.binding.inj same
      subst x
      obtain ⟨_, _, _, _, _, _, pos, prog, _, decl, _⟩ := top k rest stack equal
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (node.symm.trans pos))
      obtain rfl := Option.some.inj (body.symm.trans prog)
      rw [decl] at own
      cases (Prod.mk.inj (Option.some.inj own)).2

theorem callerCleanupTurn {f owner k : Frame P} {rest : List (Frame P)}
    {head : Pending} {tail : List Pending} (reach : run.Reached m) (live : m.ended = none)
    (before : Reaches run.code run.env (Machine.start run.code) m)
    (look : m.strand? s = some y) (step : stepBy run.code run.env m s = some u)
    (due : y.pending = head :: tail) (stack : y.frames = k :: rest)
    (caller : owner ∈ rest) (act : owner.act = f.readAct) :
    ∀ name, BindingTurn run name m f u := by
  have nd : (y.frames.map Frame.act).Nodup :=
    (List.nodup_append.mp (StrandOrigins.everyone before _ _ look).nodup).1
  rw [stack, List.map_cons, List.nodup_cons] at nd
  intro name
  have present : owner ∈ y.frames := by rw [stack]; exact List.mem_cons_of_mem _ caller
  apply cleanupTurn reach live look step due present act
  intro g fs frames equal
  cases stack.symm.trans frames
  exact (nd.1 (List.mem_map.mpr ⟨owner, caller, equal.symm⟩)).elim

#print axioms cleanupTurn
#print axioms callerCleanupTurn

def RangeTurn (run : SeqRun C P T) (name : String) (m : Machine P) (f : Frame P) (u : Machine P) : Prop :=
  BindingTurn run name m f u ∨ PartTurn run.code run.env m u f.readAct name

def waitLinks (run : SeqRun C P T) (name : String) : Links P := fun m f u g i =>
  links run.toRealized m f u g i ∧ RangeTurn run name m f u

theorem waitRanges (run : SeqRun C P T) (name : String) (n : Nat) (lo hi : Sym) :
    Compatible (waitLinks run name) (rangeDemand run.tc name n lo hi) := by
  apply rangeInfoCompatible
  intro m f u g i edge
  obtain ⟨link, turn⟩ := edge
  rcases turn with turn | part
  case inr =>
    rw [links_activation link]
    exact part.info.symm
  apply congrArg rangeInfo
  rcases turn with row | host | turn
  · rw [links_activation link]
    exact row.binding.symm
  · rw [links_activation link]
    exact host.binding.symm
  rcases turn with other | ⟨s, y, look, empty, step, mode⟩
  · exact otherBinding (run := run) (i := i) ⟨link, other⟩ name
  rw [links_activation link]
  rcases mode with ⟨o, hd, seen, p, guard⟩ |
    ⟨reach, ids, p, k, rest, owner, join, stack, present, act, slotRef⟩
  · obtain ⟨w, e, taken, rfl⟩ := ConsumeKeeps.stepBy_commit step
    obtain ⟨live, ⟨st, hit, running⟩, more⟩ := stepStrand_next_shape taken
    have eq := Option.some.inj (look.symm.trans hit); subst st
    have stored := StackOrder.atomic_store live look running more empty guard taken
    change _ = w.store.root? _
    rw [stored]
  · rw [← act]
    exact (joinReference reach look empty join stack present slotRef step).symm

#print axioms waitRanges

end Waiting

omit [PointReading P] in
/-- A transport chain never changes the symbol. Thus compatibility can
be proved separately at each identity, including its loop and path. -/
theorem compatibleBySymbol {link : Links P} {need : Demand P}
    (each : ∀ i, ∃ edges : Links P, ∃ demands : Demand P, Compatible edges demands ∧
      (∀ m f u g, link m f u g i → edges m f u g i) ∧
      (∀ m f n, need m f i n → demands m f i n)) :
    Compatible link need := by
  intro m f i n k left right
  obtain ⟨edges, demands, unique, step, direct⟩ := each i
  have lift : ∀ x y j z, Closed link need x y j z → j = i → Closed edges demands x y j z := by
    intro x y j z h
    induction h with
    | direct hit =>
      intro eq
      subst i
      exact .direct (direct _ _ _ hit)
    | forward edge _ ih =>
      intro eq
      subst i
      exact .forward (step _ _ _ _ edge) (ih rfl)
    | backward edge _ ih =>
      intro eq
      subst i
      exact .backward (step _ _ _ _ edge) (ih rfl)
  exact unique m f i n k (lift _ _ _ _ left rfl) (lift _ _ _ _ right rfl)

def headerNeeds (run : SeqRun C P T) : Demand P := fun m f i n =>
  match i with
  | .header j name root [.range] _ =>
    rangeDemand run.tc name 0 (.header j name root [.range] 0)
      (.header j name root [.range] 1) m f i n
  | _ => False

/-- Other identities have no demands here, so all their original
equalities remain in force and the assignment defaults them to zero. -/
def headerEdges (run : SeqRun C P T) : Links P := fun m f u g i =>
  links run.toRealized m f u g i ∧
    ∀ j name root e, i = .header j name root [.range] e → RangeTurn run name m f u

theorem headerCompatible (run : SeqRun C P T) :
    Compatible (headerEdges run) (headerNeeds run) := by
  apply compatibleBySymbol
  intro i
  by_cases h : ∃ j name root e, i = .header j name root [.range] e
  · obtain ⟨j, name, root, e, rfl⟩ := h
    exact ⟨_, _, waitRanges run name 0 (.header j name root [.range] 0)
      (.header j name root [.range] 1), fun _ _ _ _ edge => ⟨edge.1, edge.2 j name root e rfl⟩,
      fun _ _ _ hit => hit⟩
  · have empty : ∀ m f n, ¬ headerNeeds run m f i n := by
      intro m f n hit
      cases i with
      | «at» => exact hit
      | header j name root path e =>
        cases path with
        | nil => exact hit
        | cons tag tail =>
          cases tail with
          | cons => cases tag <;> exact hit
          | nil =>
            cases tag <;> first | exact hit | exact h ⟨j, name, root, e, rfl⟩
    refine ⟨headerEdges run, fun _ _ _ _ => False, ?_, fun _ _ _ _ edge => edge, empty⟩
    exact necessary (fun _ _ _ => 0) (fun _ _ _ _ bad => bad.elim) (fun _ _ _ _ _ _ => rfl)

#print axioms headerCompatible

/-- A single assignment for every directly sliced binding at every
header. It preserves the selected location and its layout at the same
time, for any root typing, as well as all the indicated wait equalities. -/
theorem headerAssignment (run : SeqRun C P T) :
    ∃ v : Machine P → Frame P → Valuation,
      (∀ m f u g i, headerEdges run m f u g i → v u g i = v m f i) ∧
      (∀ m f i, (∀ n, ¬ Closed (headerEdges run) (headerNeeds run) m f i n) → v m f i = 0) ∧
      ∀ (m : Machine P) (f : Frame P) j name x (t : T) lo hi (held : Held) ts w,
        let l := (Loc.path ⟨.binding x, [.range t lo hi]⟩).atHeader j name
        m.store.root? (.binding f.readAct name) = some held →
        held.targets = some ts →
        locHolds run.tc w m.store f.readAct l ts held.base = true →
        locHolds run.tc (v m f) m.store f.readAct l ts held.base = true ∧
        ∀ rt, l.knownTyped run.tc (v m f) m.store rt f.readAct =
          l.knownTyped run.tc w m.store rt f.readAct := by
  obtain ⟨v, hit, same, empty⟩ := solve (headerCompatible run)
  refine ⟨v, same, empty, ?_⟩
  intro m f j name x t lo hi held ts w l got targets holds
  let id := Sym.header j name (.binding x) [.range]
  let p : RPlace T := ⟨.binding x, []⟩
  have agree : ∀ i ∈ l.known.steps.flatMap StepR.syms, v m f i = w i := by
    intro i mem
    change i ∈ [id 0, id 1] at mem
    have which : i = id 0 ∨ i = id 1 := by simpa using mem
    apply hit m f i (w i)
    apply Closed.direct
    have demand : rangeDemand run.tc name 0 (id 0) (id 1) m f i (w i) :=
      ⟨w, p, .one (Place.binding f.readAct x), t, held, ts, got, targets, rfl, rfl, holds, which, rfl⟩
    rcases which with rfl | rfl <;> exact demand
  refine ⟨(locHolds_congr l _ _ agree).trans holds, ?_⟩
  intro rt
  unfold Loc.knownTyped
  rw [TargetIdentities.bases_congr _ _ agree]

#print axioms headerAssignment

/-- Targets whose known prefix either uses no symbols or is a direct
slice of a binding. Different alternatives may name different roots. -/
def DirectTargets (h : Holder T) : Prop :=
  ∀ l ∈ h.targets, l.known.steps.flatMap StepR.syms = [] ∨
    ∃ j x t lo hi, l = (Loc.path ⟨.binding x, [.range t lo hi]⟩).atHeader j h.name

/-- One valuation supplies the renewal clause of CapturesCarried and
HeaderLayouts at all such landings. In particular a successful layout
retains the very same alternative that witnessed its location. -/
theorem headerRenewals (run : SeqRun C P T) :
    ∃ v : Machine P → Frame P → Valuation,
      (∀ m f u g i, headerEdges run m f u g i → v u g i = v m f i) ∧
      ∀ m f u g next rb a, Landing run.toRealized m f u g next rb a →
        (∀ h ∈ a.holders, h.invalid = none → h.name ∈ rb → DirectTargets h) →
        (∀ h ∈ a.holders, h.invalid = none → h.name ∈ rb →
          (∃ w, holderSelected run.tc w u.store g.readAct h = true) →
          holderSelected run.tc (v u g) u.store g.readAct h = true) ∧
        ∀ rt, HeaderLayouts run.tc rb a (v u g) u.store rt g.readAct := by
  obtain ⟨v, same, _, recover⟩ := headerAssignment run
  refine ⟨v, same, ?_⟩
  intro m f u g next rb a _ direct
  have keep (h : Holder T) (mem : h ∈ a.holders) (valid : h.invalid = none) (reb : h.name ∈ rb)
      (l : Loc T) (member : l ∈ h.targets) (held : Held) (ts : List Place) (w : Valuation)
      (got : u.store.root? (.binding g.readAct h.name) = some held) (targets : held.targets = some ts)
      (holds : locHolds run.tc w u.store g.readAct l ts held.base = true) :
      locHolds run.tc (v u g) u.store g.readAct l ts held.base = true ∧
      ∀ rt, l.knownTyped run.tc (v u g) u.store rt g.readAct =
        l.knownTyped run.tc w u.store rt g.readAct := by
    rcases direct h mem valid reb l member with empty | ⟨j, x, t, lo, hi, rfl⟩
    · have agree : ∀ i ∈ l.known.steps.flatMap StepR.syms, v u g i = w i := by simp [empty]
      refine ⟨(locHolds_congr l _ _ agree).trans holds, ?_⟩
      intro rt
      unfold Loc.knownTyped
      rw [TargetIdentities.bases_congr _ _ agree]
    · exact recover u g j h.name x t lo hi held ts w got targets holds
  constructor
  · rintro h mem valid reb ⟨w, selected⟩
    unfold holderSelected at selected ⊢
    cases got : u.store.root? (.binding g.readAct h.name) with
    | none => simp [got] at selected
    | some held =>
      cases targets : held.targets with
      | none => simp [got, targets] at selected
      | some ts =>
        simp only [got, targets] at selected
        simp only [targets]
        obtain ⟨l, member, holds⟩ := List.any_eq_true.mp selected
        exact List.any_eq_true.mpr ⟨l, member, (keep h mem valid reb l member held ts w got targets holds).1⟩
  · rintro rt h mem valid reb ⟨w, located⟩
    unfold holderLocated at located ⊢
    cases got : u.store.root? (.binding g.readAct h.name) with
    | none => simp [got] at located
    | some held =>
      cases targets : held.targets with
      | none => simp [got, targets] at located
      | some ts =>
        simp only [got, targets] at located
        simp only [targets]
        obtain ⟨l, member, both⟩ := List.any_eq_true.mp located
        obtain ⟨holds, typed⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨sel, layout⟩ := keep h mem valid reb l member held ts w got targets holds
        exact List.any_eq_true.mpr ⟨l, member, Bool.and_eq_true_iff.mpr ⟨sel, (layout rt).trans typed⟩⟩

#print axioms headerRenewals

/-- A single assignment across the supported landings and suspended
frames. Only retained range identities need a wait turn at their own
name. A caller below a join has a distinct activation, so its entire
valuation is preserved without inspecting any of its declarations. -/
theorem rangeLandings (run : SeqRun C P T) :
    ∃ v : Machine P → Frame P → Valuation,
      (∀ m f u g next rb a, Landing run.toRealized m f u g next rb a →
        (∀ h ∈ a.holders, h.invalid = none → h.name ∈ rb → DirectTargets h) →
        (∀ j name root e, Retained rb a (.header j name root [.range] e) →
          RangeTurn run name m f u) →
        CapturesCarried run.tc rb a (v m f) (v u g) u.store g.readAct ∧
          ∀ rt, HeaderLayouts run.tc rb a (v u g) u.store rt g.readAct) ∧
      (∀ m f u g st next, Edge run.toRealized m f u g st next →
        ∀ h rest k tail, speakers st.frames = h :: rest → f ∈ rest →
          speakers next.frames = k :: tail → g ∈ tail →
          (∀ name, RangeTurn run name m f u) → v u g = v m f) := by
  obtain ⟨v, same, renew⟩ := headerRenewals run
  refine ⟨v, ?_, ?_⟩
  · intro m f u g next rb a land direct turns
    obtain ⟨selected, layouts⟩ := renew m f u g next rb a land direct
    have keep (i : Sym) (held : Retained rb a i) : v u g i = v m f i := by
      apply same
      refine ⟨.inr ⟨next, rb, a, land, held⟩, ?_⟩
      intro j name root e eq
      subst i
      exact turns j name root e held
    refine ⟨?_, layouts⟩
    intro h mem valid
    refine ⟨selected h mem valid, ?_⟩
    intro fixed
    exact ⟨fun l hl i hi => keep i ⟨h, mem, valid, fixed, .inl ⟨l, hl, hi⟩⟩,
      fun d hd i hi plain => keep i ⟨h, mem, valid, fixed, .inr ⟨d, hd, hi, plain⟩⟩⟩
  · intro m f u g st next edge h rest k tail top prior head below turn
    exact funext fun i => same m f u g i
      ⟨.inl ⟨st, next, edge, h, rest, k, tail, top, prior, head, below⟩, fun _ name _ _ _ => turn name⟩

theorem waitLandings (run : SeqRun C P T) :
    ∃ v : Machine P → Frame P → Valuation,
      (∀ m f u g next rb a, Landing run.toRealized m f u g next rb a →
        (∀ h ∈ a.holders, h.invalid = none → h.name ∈ rb → DirectTargets h) →
        (∀ j name root e, Retained rb a (.header j name root [.range] e) →
          BindingTurn run name m f u) →
        CapturesCarried run.tc rb a (v m f) (v u g) u.store g.readAct ∧
          ∀ rt, HeaderLayouts run.tc rb a (v u g) u.store rt g.readAct) ∧
      (∀ m f u g st next, Edge run.toRealized m f u g st next →
        ∀ h rest k tail, speakers st.frames = h :: rest → f ∈ rest →
          speakers next.frames = k :: tail → g ∈ tail →
          (∀ name, BindingTurn run name m f u) → v u g = v m f) := by
  obtain ⟨v, land, wait⟩ := rangeLandings run
  exact ⟨v, fun m f u g next rb a edge direct turns =>
    land m f u g next rb a edge direct fun j name root e held => .inl (turns j name root e held),
    fun m f u g st next edge h rest k tail top prior head below turn =>
      wait m f u g st next edge h rest k tail top prior head below fun name => .inl (turn name)⟩

#print axioms rangeLandings

theorem callerJoinTurn {run : SeqRun C P T} {m u : Machine P} {f k owner : Frame P}
    {s : StrandId} {y : Strand P} {rest : List (Frame P)} {ids : List StrandId} {p : P}
    (reach : run.Reached m) (look : m.strand? s = some y) (empty : y.pending = [])
    (step : stepBy run.code run.env m s = some u) (mode : y.mode = .joining ids [] p)
    (stack : y.frames = k :: rest) (caller : owner ∈ rest)
    (act : owner.act = f.readAct) (before : Reaches run.code run.env (Machine.start run.code) m) :
    ∀ name, BindingTurn run name m f u := by
  intro name
  have nd : (y.frames.map Frame.act).Nodup :=
    (List.nodup_append.mp (StrandOrigins.everyone before _ _ look).nodup).1
  rw [stack, List.map_cons, List.nodup_cons] at nd
  have apart : k.act ≠ owner.act := fun eq => nd.1 (List.mem_map.mpr ⟨owner, caller, eq.symm⟩)
  have present : owner ∈ y.frames := by rw [stack]; exact List.mem_cons_of_mem _ caller
  exact .inr (.inr (.inr ⟨s, y, look, empty, step, .inr ⟨reach, ids, p, k, rest, owner, mode, stack,
    present, act, fun eq => (apart eq).elim⟩⟩))

private theorem belowSpeaker {k f h : Frame P} {fs rest : List (Frame P)}
    (top : speakers (k :: fs) = h :: rest) (below : f ∈ rest) : f ∈ speakers fs := by
  have shape : speakers (k :: fs) = match speakers fs with
    | [] => [k]
    | g :: gs => if k.act != k.readAct && k.readAct == g.readAct then k :: gs else k :: g :: gs := rfl
  rw [shape] at top
  cases e : speakers fs with
  | nil =>
    rw [e] at top
    cases top
    cases below
  | cons g gs =>
    rw [e] at top
    change (if k.act != k.readAct && k.readAct == g.readAct then k :: gs else k :: g :: gs) =
      h :: rest at top
    split at top
    · cases top
      exact List.mem_cons_of_mem _ below
    · cases top
      exact below

omit [DecidableEq T] in
/-- A lower speaker may itself be an ordered member. Recover its
actual owner from the lower stack before using activation uniqueness. -/
theorem waitingOwner {run : SeqRun C P T} {m : Machine P} {s : StrandId} {y : Strand P}
    {f h : Frame P} {rest : List (Frame P)}
    (stood : InOrder.Stood run.nodeOf run.prog m) (look : m.strand? s = some y)
    (top : speakers y.frames = h :: rest) (below : f ∈ rest) :
    ∃ k fs owner, y.frames = k :: fs ∧ owner ∈ fs ∧ owner.act = f.readAct := by
  have stand := (stood y (List.mem_of_find?_eq_some look)).1
  cases stack : y.frames with
  | nil =>
    rw [stack] at top
    cases top
  | cons k fs =>
    rw [stack] at stand top
    have lower := belowSpeaker top below
    rw [InOrder.standing_speakers run.code stand.tail] at lower
    obtain ⟨z, mem, rfl⟩ := List.mem_map.mp lower
    obtain ⟨owner, caller, _, act⟩ := stand.tail.owners run.code z mem
    have reads := act.symm.trans (InOrder.standing_original run.code stand.tail z mem).1
    exact ⟨k, fs, owner, rfl, caller, reads⟩

theorem waitingTurns {run : SeqRun C P T} {m u : Machine P} {s : StrandId} {y : Strand P}
    {f g h : Frame P} {rest : List (Frame P)} {next : Strand P}
    (edge : Edge run.toRealized m f u g y next) (reach : run.Reached m)
    (stood : InOrder.Stood run.nodeOf run.prog m)
    (look : m.strand? s = some y) (step : stepBy run.code run.env m s = some u)
    (top : speakers y.frames = h :: rest) (below : f ∈ rest)
    (kind : y.pending ≠ [] ∨ (∃ ids p, y.mode = .joining ids [] p) ∨
      ∃ o hd seen p, y.mode = .atomic o hd seen p) :
    ∀ name, BindingTurn run name m f u := by
  obtain ⟨k, fs, owner, stack, caller, reads⟩ := waitingOwner (run := run) stood look top below
  cases due : y.pending with
  | cons head tail =>
    obtain ⟨_, _, taken⟩ := stepBy_next step
    exact callerCleanupTurn reach (stepStrand_next_shape taken).1 edge.reached look step due stack caller reads
  | nil =>
    rcases kind with pending | ⟨ids, p, mode⟩ | atomic
    · exact (pending due).elim
    · exact callerJoinTurn reach look due step mode stack caller reads edge.reached
    · exact fun _ => .inr (.inr (.inr ⟨s, y, look, due, step, .inl atomic⟩))

/-- No sequential realization of the current machine is needed to
retire an activation. A pending drop and a live frame cannot share it. -/
theorem waitingDrop {run : SeqRun C P T} {m u : Machine P} {s : StrandId} {y next : Strand P}
    {f g h : Frame P} {rest : List (Frame P)} {a : ActId} {ps : List Pending}
    (edge : Edge run.toRealized m f u g y next) (stood : InOrder.Stood run.nodeOf run.prog m)
    (look : m.strand? s = some y) (step : stepBy run.code run.env m s = some u)
    (top : speakers y.frames = h :: rest) (below : f ∈ rest) (due : y.pending = .drop a :: ps) :
    ∀ name, BindingTurn run name m f u := by
  obtain ⟨k, fs, owner, stack, caller, reads⟩ := waitingOwner (run := run) stood look top below
  have once : (y.frames.map Frame.act ++ StrandOrigins.dropsOf (.drop a :: ps)).Nodup := by
    rw [← due]
    exact (StrandOrigins.everyone edge.reached _ _ look).nodup
  have active : f.readAct ∈ y.frames.map Frame.act := by
    rw [stack]
    exact List.mem_map.mpr ⟨owner, List.mem_cons_of_mem _ caller, reads⟩
  intro name
  exact .inl ⟨s, y, step, look, .inl ⟨.drop a, ps, due, fun eq =>
    (List.nodup_append.mp once).2.2 _ active a List.mem_cons_self eq⟩⟩

/-- The access condition is on the actual events and uses the owner
of the lower speaker even when that speaker is a member. -/
theorem waitingLaunch {run : SeqRun C P T} {m u : Machine P} {s : StrandId} {y next : Strand P}
    {f g h k : Frame P} {rest fs : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (edge : Edge run.toRealized m f u g y next) (stood : InOrder.Stood run.nodeOf run.prog m)
    (look : m.strand? s = some y) (step : stepBy run.code run.env m s = some u)
    (top : speakers y.frames = h :: rest) (below : f ∈ rest)
    (empty : y.pending = []) (mode : y.mode = .run) (stack : y.frames = k :: fs)
    (row : execRow y.reach (Code.rowAt run.code k.point k.act) m.store [] = .ok store evs ctl)
    (reads : ∀ access ∈ RowEvent.accesses evs, access.kind ≠ .read →
      ∀ name, access.place.root ≠ .binding f.readAct name)
    (launch : beginsActivation ctl) : ∀ name, BindingTurn run name m f u := by
  obtain ⟨_, _, owner, frames, caller, act⟩ := waitingOwner (run := run) stood look top below
  have present : owner ∈ y.frames := by rw [frames]; exact List.mem_cons_of_mem _ caller
  intro name
  left
  rw [← act]
  exact RowTurn.ofLaunch edge.reached step look empty mode stack present row
    (fun access mem write => by rw [act]; exact reads access mem write name) launch

theorem waitingLocal {run : SeqRun C P T} {m u : Machine P} {s : StrandId} {y next : Strand P}
    {f g h k : Frame P} {rest fs : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (edge : Edge run.toRealized m f u g y next) (stood : InOrder.Stood run.nodeOf run.prog m)
    (look : m.strand? s = some y) (step : stepBy run.code run.env m s = some u)
    (top : speakers y.frames = h :: rest) (below : f ∈ rest)
    (empty : y.pending = []) (mode : y.mode = .run) (stack : y.frames = k :: fs)
    (row : execRow y.reach (Code.rowAt run.code k.point k.act) m.store [] = .ok store evs ctl)
    (writes : ∀ access ∈ RowEvent.accesses evs, access.kind ≠ .read → writesHere k.act access.place)
    (dest : localControl y k ctl) : ∀ name, BindingTurn run name m f u := by
  obtain ⟨_, _, owner, frames, caller, act⟩ := waitingOwner (run := run) stood look top below
  have lower : owner ∈ fs := (List.cons.inj (frames.symm.trans stack)).2 ▸ caller
  intro name
  left
  rw [← act]
  exact RowTurn.localCaller edge.reached step look empty mode stack lower row writes dest name

#print axioms waitingLocal
#print axioms waitingDrop
#print axioms waitingLaunch
#print axioms waitingTurns
#print axioms waitLandings
#print axioms callerJoinTurn

end Kernel.ArrivalValues.Histories
