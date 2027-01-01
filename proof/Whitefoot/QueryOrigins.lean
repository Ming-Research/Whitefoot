module

public import Whitefoot.QueryOperations
public import Whitefoot.OwnProofs.Joins
public import Whitefoot.StateProof.Header.Correspondence

/-! # The state integer at a recorded position -/

@[expose] public section


namespace Kernel.ArrivalValues.QueryOrigins

open StateProof StateProof.Growing

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {u : SValuation}
  {T : Type} {act : ActId} {val v : Valuation} {heads : Nat → Option String}
  {b : Body T} {j : Nat}

/-- Read the binding in the entering store only for a first-event capture. -/
theorem ordinary (pt : AtPoint st a u) (formation : Formation b j st a act val)
    {n : Nat} (site : OffsetAt b j st (.at n))
    (plain : ∀ r, b.syms.lookup (.at n) = some r → st.formal? r = none)
    {x : String} (name : symValue heads b j st (.at n) = some x) :
    contentIndex (evalAll σ u st) x = some (val (.at n) : Int) := by
  cases hn : b.nodes[j]? with
  | none => simp [symValue, symTerm, hn] at name
  | some node =>
    cases he : node.evs.head? with
    | none => simp [symValue, symTerm, hn, he] at name
    | some e =>
      by_cases cap : e.capturesSymbol b (.at n) = true
      · obtain ⟨offset, typed⟩ := site node e hn he cap
        cases hs : b.syms.lookup (.at n) with
        | none => simp [symValue, symTerm, hn, hs] at name
        | some r =>
          cases hx : st.sourceNameOf r with
          | none => simp [symValue, symTerm, hn, hs, hx] at name
          | some src =>
            obtain ⟨ver, _, hv, _⟩ := typed r hs
            obtain ⟨y, hy, hr⟩ := Option.map_eq_some_iff.mp ((foundSymbol _ _).trans hs)
            obtain ⟨bits, signed, get⟩ := formation.offsets node e hn he n cap offset y hy
            change y.2 = r at hr
            rw [hr] at get
            have lookup := sourceName hx
            obtain ⟨p, hp, cell, _⟩ := HeaderBinder.plain_agrees pt.cover (plain r hs) hv
            cases Option.some.inj (hp.symm.trans (formation.bindings src r lookup))
            have stored := cell.symm.trans get
            simp [symValue, symTerm, hn, he, cap, guard, hs, hx, lookup, hv] at name
            split at name
            · next k y ty eq =>
              obtain ⟨mem, id⟩ := node?_mem eq
              have value := node_content pt.wf u mem
              change contentIn (evalAll σ u st) k = contentIn (evalAll σ u st) y at value
              change k = ver at id
              rw [id] at value
              have read := value.symm.trans stored
              split at name
              · cases name
                simp [contentIndex, contentValue, read]
              · contradiction
            · contradiction
      · simp [symValue, symTerm, hn, he, cap, guard, failure] at name

/-- Drop a known prefix without losing the tags identifying the following step. -/
theorem atStep {w old : Valuation} {l : Nat} {g : String} {root : SRoot}
    (pre : List (StepR T)) (s : StepR T) (tail : List (StepR T)) (tags : List StepTag)
    (agreement : Joins.HeaderAgree w old l g root tags (pre ++ s :: tail))
    {e : Nat} {i : Sym} (pos : Joins.symAt s e = some i) :
    w (.header l g root (tags ++ pre.map StepR.tag ++ [s.tag]) e) = old i := by
  induction pre generalizing tags with
  | nil =>
    simp only [List.nil_append, Joins.HeaderAgree] at agreement
    simpa using agreement.1 e i pos
  | cons t rest ih =>
    simp only [List.cons_append, Joins.HeaderAgree] at agreement
    simpa [List.append_assoc] using ih (tags ++ [t.tag]) agreement.2

/-- The prefix records the incoming target and the exact path picked
before conversion. Readings are ordered by step and endpoint. -/
structure Delivery (T : Type) where
  path : RPlace T
  incoming : RefTarget
  location : Loc T
  operands : List (Sym × Nat)

def captureList (p : RPlace T) (v : Valuation) : List (Sym × Nat) :=
  (p.steps.flatMap StepR.syms).map fun i => (i, v i)

/-- One prefix supplies all visits used at this frame. A visit fixes
the entering and published states and the delivered path for each holder. -/
structure VisitAt (σ : StateSetting) (T : Type) where
  input : State σ
  prior : SValuation
  summary : State σ
  visit : SValuation
  arrival : ArrivalAt σ
  cover : CoversUnder σ summary arrival visit
  old : Valuation
  entering : State σ
  info : HeaderInfo
  nexts : List (State σ)
  arrived : ArrivesAtHeader σ entering info nexts input arrival prior
  summaryEq : summary = headerSummaries entering info
  ownerState : AState T
  edge : AState T
  records : String → Option (Delivery T)
  own : σ.Ty → Option T
  types : Root → Option T

/-- The single edge record is looked up by holder. Both the input
selection and the converted alternative are checked on that record. -/
structure Delivered (tc : TypeCells T) (cut : VisitAt σ T) (act : ActId)
    (l : Nat) (g : String) (p : RPlace T) (t : RefTarget) (loc : Loc T) : Prop where
  recorded : cut.records g = some ⟨p, t, loc, captureList p cut.old⟩
  chosen : incomingTargets cut.input cut.prior g = [t]
  placement : cut.arrival.place g = some (Place.binding act g)
  live : σ.refValid cut.arrival.history (Place.binding act g).root = true
  before : ∃ h ∈ cut.edge.holders, h.name = g ∧ h.invalid = none ∧
    ∃ candidate ∈ h.targets, candidate.known = p
  after : ∃ h ∈ cut.ownerState.holders, h.name = g ∧ h.invalid = none ∧ loc ∈ h.targets
  root : p.root.isRootOf cut.summary t.root = true
  prefixEq : ∃ pre tail, p.steps = pre ++ tail ∧
    loc.known = (RPlace.atHeader l g ⟨p.root, pre⟩)
  typed : ∃ ty, cut.summary.versionType t.root [] = some ty ∧
    ∃ d : HeaderLoc, d.describes t = true ∧ HeaderPaths.Matches tc cut.own cut.summary l g d loc

theorem Delivered.unique {tc : TypeCells T} {cut : VisitAt σ T} {l g p t loc q t' loc'}
    (one : Delivered tc cut act l g p t loc) (two : Delivered tc cut act l g q t' loc') :
    p = q ∧ t = t' ∧ loc = loc' := by
  have same := Option.some.inj (one.recorded.symm.trans two.recorded)
  exact ⟨congrArg Delivery.path same, congrArg Delivery.incoming same, congrArg Delivery.location same⟩

/-- The same incoming index in the two descriptions. The prefix may stop
before an unknown tail. The named index is paired by the header's zip. -/
structure Published (tc : TypeCells T) (cut : VisitAt σ T) (act : ActId) (st : State σ) (u : SValuation) (heads : Nat → Option String)
    (val : Valuation) (l : Nat) (g : String) (root : SRoot) (path : List StepTag) (e : Nat) where
  incoming : RefTarget
  target : RefTarget
  head : String
  loopName : heads l = some head
  headEq : head = cut.info.name
  selected : ((cut.summary.targetsOf cut.summary.nodes.length (headSummary head g)).filter
    (RefTarget.selected cut.visit (evalAll σ cut.visit cut.summary))) = [target]
  recorded : HeaderPaths.Recorded cut.input cut.summary cut.prior cut.visit incoming target
  pre : List (StepR T)
  step : StepR T
  tail : List (StepR T)
  atPath : path = pre.map StepR.tag ++ [step.tag]
  operand : Sym
  atEnd : Joins.symAt step e = some operand
  desc : HeaderLoc
  describes : desc.describes incoming = true
  sameRoot : desc.root = incoming.root
  location : Loc T
  delivered : Delivered tc cut act l g ⟨root, pre ++ step :: tail⟩ incoming location
  matched : HeaderPaths.Matches tc cut.own cut.summary l g desc location
  known : ∃ suffix, suffix <+: tail ∧ location.known = (RPlace.atHeader l g ⟨root, pre ++ step :: suffix⟩)
  converted : Joins.HeaderAgree val cut.old l g root [] (pre ++ [step])
  source : String
  published : String
  publishedAt : target.path.subscripts[(pre.flatMap StepR.syms).length]? = some published
  sourceAt : incoming.path.subscripts[(pre.flatMap StepR.syms).length]? = some source
  names : identityIn heads cut.summary (.header l g root path e) = some published
  read : contentIndex (evalAll σ cut.prior cut.input) source = some (cut.old operand : Int)
  retained : identityIn heads st (.header l g root path e) = identityIn heads cut.summary (.header l g root path e)
  kept : contentIn (evalAll σ u st) published = contentIn (evalAll σ cut.visit cut.summary) published

theorem published {tc : TypeCells T} {cut : VisitAt σ T} {l g root path e x}
    (r : Published tc cut act st u heads val l g root path e)
    (name : identityIn heads st (.header l g root path e) = some x) :
    contentIndex (evalAll σ u st) x = some (val (.header l g root path e) : Int) := by
  have pair : (r.published, r.source) ∈ r.target.path.subscripts.zip r.incoming.path.subscripts :=
    List.mem_of_getElem? (i := (r.pre.flatMap StepR.syms).length)
      (List.getElem?_zip_eq_some.mpr ⟨r.publishedAt, r.sourceAt⟩)
  obtain ⟨z, before, _, after⟩ := r.recorded _ _ pair
  have read := r.read
  simp [contentIndex, contentValue, before] at read
  have turn := atStep r.pre r.step [] [] r.converted r.atEnd
  rw [r.retained, r.names] at name
  cases name
  have eq : val (.header l g root path e) = cut.old r.operand := by
    exact (congrArg (fun tags => val (.header l g root tags e)) r.atPath).trans turn
  simp [contentIndex, contentValue, r.kept, after, read, eq]

end Kernel.ArrivalValues.QueryOrigins

namespace Kernel.ArrivalValues.QueryOrigins

open StateProof StateProof.Growing

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {u : SValuation}
  {T : Type} {act : ActId} {val v : Valuation} {tc : TypeCells T}

/-- Storage typing and the selected guard for reads of this summary. -/
structure ExtentFacts (st : State σ) (u : SValuation) (ref : String) (n : Nat) : Prop where
  fits : ∀ x ty, (⟨x, .val (.extent ref), ty⟩ : SNode σ) ∈ st.nodes →
    inTypeRange σ (.owned (.int 64 false n)) ty = true
  guard : ∀ x ts y ty t, st.extentOf ref = some x → (⟨x, .val (.guarded ts (some y)), ty⟩ : SNode σ) ∈ st.nodes →
    (⟨y, .val (.extent ref), t⟩ : SNode σ) ∈ st.nodes →
    (ts.filter (RefTarget.selected u (evalAll σ u st))).length = 1 ∧
    inTypeRange σ (.owned (.int 64 false n)) ty = true

theorem extent {ref x base es ks} (wf : st.WellFormed = true)
    (saved : contentIn (evalAll σ u st) ref = some (.range base es ks))
    (facts : ExtentFacts st u ref es.length) (lookup : st.extentOf ref = some x) :
    contentIndex (evalAll σ u st) x = some (es.length : Int) := by
  have direct : ∀ y ty, (⟨y, .val (.extent ref), ty⟩ : SNode σ) ∈ st.nodes →
      contentIn (evalAll σ u st) y = some (.owned (.int 64 false es.length)) := by
    intro y ty mem
    have h := node_content wf u mem
    refine h.trans ?_
    rw [evalNode_val (show (⟨y, .val (.extent ref), ty⟩ : SNode σ).kind = .val (.extent ref) from rfl)]
    have raw : nodeContent σ u (evalAll σ u st) st.tyOf ⟨y, .val (.extent ref), ty⟩ =
        some (.owned (.int 64 false es.length)) := by
      simp [nodeContent, saved, derefStep]
    rw [raw]
    exact filter_some_of (facts.fits y ty mem)
  have chosen := lookup
  unfold State.extentOf at lookup
  dsimp only at lookup
  split at lookup
  · next n hf =>
    cases lookup
    have mem := List.mem_of_find?_eq_some hf
    have test := List.find?_some hf
    obtain ⟨name, kind, ty⟩ := n
    dsimp only at test ⊢
    split at test
    · next ts y =>
      obtain ⟨node, found, counts⟩ := (Option.any_eq_true _ _).mp test
      obtain ⟨inside, id⟩ := node?_mem found
      obtain ⟨z, k, t⟩ := node
      dsimp only at counts id
      subst z
      split at counts
      · next r =>
        cases beq_iff_eq.mp counts
        obtain ⟨active, fits⟩ := facts.guard _ _ _ _ _ chosen mem inside
        have h := node_content wf u mem
        have on : activeChoice u (evalAll σ u st) ts = true := by simp [activeChoice, active]
        have read : contentIn (evalAll σ u st) name = some (.owned (.int 64 false es.length)) := by
          refine h.trans ?_
          simp only [evalNode, nodeContent, on, ite_true, direct _ _ inside]
          exact filter_some_of fits
        simp [contentIndex, contentValue, read]
      · contradiction
    · contradiction
  · obtain ⟨n, hf, rfl⟩ := Option.map_eq_some_iff.mp lookup
    have mem := List.mem_of_find?_eq_some hf
    have counts := List.find?_some hf
    obtain ⟨name, kind, ty⟩ := n
    dsimp only at counts ⊢
    split at counts
    · next r =>
      cases beq_iff_eq.mp counts
      simp [contentIndex, contentValue, direct _ _ mem]
    · contradiction

/-- A range read through the path delivered by this holder. The original
symbols survive even when no element of the range is selected. -/
structure Saved [DecidableEq T] (tc : TypeCells T) (cut : VisitAt σ T) (st : State σ) (a : ArrivalAt σ) (u : SValuation)
    (act : ActId) (val : Valuation) (l : Nat) (g head : String) (p : RPlace T) where
  incoming : RPlace T
  target : RefTarget
  location : Loc T
  delivered : Delivered tc cut act l g incoming target location
  headEq : head = cut.info.name
  published : RefTarget
  chosen : ((cut.summary.targetsOf cut.summary.nodes.length (headSummary head g)).filter
    (RefTarget.selected cut.visit (evalAll σ cut.visit cut.summary))) = [published]
  known : location.known = p
  origin : ∀ mode lo hi parent, target.capture = .interval mode lo hi parent →
    ∃ ty i j, incoming.steps.getLast? = some (.range ty i j) ∧
      contentIndex (evalAll σ cut.prior cut.input) lo = some (cut.old i : Int) ∧
      contentIndex (evalAll σ cut.prior cut.input) hi = some (cut.old j : Int)
  typed : (Loc.path incoming).knownTyped tc cut.old a.store cut.types act = true
  path : p = incoming.atHeader l g
  converted : Joins.HeaderAgree val cut.old l g incoming.root [] incoming.steps
  unkeyed : ∀ i ∈ p.steps.flatMap StepR.syms, i.keyed = false
  base : RunBase
  elements : List Place
  selectors : List Place
  selected : concretize tc cut.old a.store act incoming = some (.elems base elements)
  held : cut.arrival.store.get? (Place.binding act g) = some (.range base elements selectors)
  retained : contentIn (evalAll σ u st) (headSummary head g) = cut.arrival.store.get? (Place.binding act g)
  facts : ExtentFacts st u (headSummary head g) elements.length

theorem count [DecidableEq T] {cut : VisitAt σ T} {l g head p x} (wf : st.WellFormed = true)
    (r : Saved tc cut st a u act val l g head p) (keys : KeyVals val v)
    (lookup : st.extentOf (headSummary head g) = some x) :
    ∃ z, contentIndex (evalAll σ u st) x = some z ∧ 0 ≤ z ∧ lenOf tc v a.store act p = some z.toNat := by
  refine ⟨_, extent wf (r.retained.trans r.held) r.facts lookup, Int.natCast_nonneg _, ?_⟩
  have atBase : concretize tc v a.store act p = some (.elems r.base r.elements) :=
    (concretize_congr p (fun i hi => keys i (r.unkeyed i hi))).trans
      ((congrArg (concretize tc val a.store act) r.path).trans
        ((Joins.concretize_atHeader r.incoming r.converted).trans r.selected))
  simp [lenOf, atBase]

variable [DecidableEq T] {prog : OwnProgram T} {pr : Nat → Nat → Query T → Bool}
  {heads : Nat → Nat → Option String} {fn j : Nat}

/-- Operands of each recorded operation, indexed before the question.
Only a final pair of converted range endpoints can name a saved length. -/
structure Paths (_asked : Coverage tc prog heads pr fn j st) (a : ArrivalAt σ)
    (u : SValuation) (act : ActId) (val : Valuation) where
  history : Nat → Option (VisitAt σ T)
  reading : ∀ l cut, history l = some cut → ∀ b, prog[fn]? = some b →
    HeaderPaths.Reading tc cut.own b (pr fn) l (heads fn) cut.entering cut.input cut.info cut.ownerState
  fixed : ∀ b (s : Site b j) q, prog[fn]? = some b → s.asks tc (pr fn) q →
    ∀ (k : Nat) n, s.op.offsets[k]? = some (Sym.at n) →
    OffsetAt b j st (.at n) ∧ ∀ r, b.syms.lookup (.at n) = some r → st.formal? r = none
  indices : ∀ b (s : Site b j) q, prog[fn]? = some b → s.asks tc (pr fn) q →
    ∀ (k : Nat) l g root path e,
    s.op.offsets[k]? = some (Sym.header l g root path e) →
    (identityIn (heads fn) st (.header l g root path e)).isSome = true →
    ∃ cut, history l = some cut ∧ Nonempty (Published tc cut act st u (heads fn) val l g root path e)
  ranges : ∀ b (s : Site b j) q, prog[fn]? = some b → s.asks tc (pr fn) q →
    ∀ x, s.operands = .bound x → ∀ p, p = x.place.take x.atStep →
    ∀ t l g root path l' g' root' path' head,
      p.steps.getLast? = some (.range t (.header l g root path 0) (.header l' g' root' path' 1)) →
      heads fn l = some head → (rangeLength (heads fn) st p).isSome = true →
      ∃ cut, history l = some cut ∧ Nonempty (Saved tc cut st a u act val l g head p)

theorem inputs (pt : AtPoint st a u)
    (coverage : Coverage tc prog heads pr fn j st)
    (paths : Paths coverage a u act val)
    (reads : ∀ b, prog[fn]? = some b → Formation b j st a act val) :
    HeaderInputs tc prog heads pr fn j st a u act val := by
  intro b q clause hb yes none_ tr v keys
  obtain ⟨s, ask⟩ := coverage.covers b q clause hb yes none_ tr
  obtain ⟨ns, _, order, base⟩ := Site.origins ask
  constructor
  · intro i hi x name
    have mem := List.mem_map_of_mem (f := some) hi
    rw [← order] at mem
    obtain ⟨k, _, pos⟩ := List.mem_map.mp mem
    refine ⟨(val i : Int), ?_, Int.natCast_nonneg _, ?_⟩
    · cases i with
      | «at» n =>
        obtain ⟨typed, plain⟩ := paths.fixed b s q hb ask k n pos
        exact ordinary pt (reads _ hb) typed plain name
      | header l g root path e =>
        change identityIn (heads fn) st (.header l g root path e) = some x at name
        obtain ⟨_, _, ⟨r⟩⟩ := paths.indices b s q hb ask k _ _ _ _ _ pos (by rw [name]; rfl)
        exact published r name
    · suffices i.keyed = false by simpa using keys i this
      cases i with
      | «at» => rfl
      | header l g root path e =>
        change identityIn (heads fn) st (.header l g root path e) = some x at name
        by_cases h : (Sym.header l g root path e).keyed = true
        · simp [identityIn, h] at name
        · exact Bool.eq_false_iff.mpr h
  · intro p hp x lookup
    obtain ⟨slot, which, prefixEq⟩ := base p hp
    have present : (rangeLength (heads fn) st p).isSome = true := by rw [lookup]; rfl
    unfold rangeLength at lookup
    split at lookup
    · next t l g root path l' g' root' path' last =>
      split at lookup
      · split at lookup
        · cases lookup
        · next head known =>
          obtain ⟨_, _, ⟨r⟩⟩ := paths.ranges b s q hb ask slot which p prefixEq _ _ _ _ _ _ _ _ _ _ last known present
          split at lookup
          · split at lookup
            · exact count pt.wf r keys lookup
            · cases lookup
          · cases lookup
      · cases lookup
    · cases lookup

#print axioms inputs

end Kernel.ArrivalValues.QueryOrigins

namespace Kernel.ArrivalValues.QueryOrigins

variable {σ : StateSetting} {T P : Type} [DecidableEq T] {tc : TypeCells T}
  {prog : OwnProgram T} {pr : Nat → Nat → Query T → Bool}
  {heads : Nat → Nat → Option String} {fn j : Nat} {st : State σ} {a : ArrivalAt σ}
  {m : Machine P} {f : Frame P} {u : SValuation}

/-- The body of HeadersAgree at the given arrival. Source readings may
use a different activation, so take the observations at that activation. -/
theorem atFrame [PointReading P] (val : Machine P → Frame P → Valuation)
    (store : a.store = m.store) (pt : AtPoint st a u)
    (asked : Coverage tc prog heads pr fn j st)
    (paths : Paths asked a u f.readAct (val m f))
    (reads : ∀ b, prog[fn]? = some b → Formation b j st a f.readAct (val m f)) :
    ∀ b q clause, prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = none →
    q.toValues (heads fn) b j st = some clause →
    ∃ w, CoversUnder σ st a w ∧
      (Holds σ.toRelSetting (Kernel.frameOf σ st (evalAll σ w st) a.entry a.store a.history) clause →
        ∀ v, KeyVals (val m f) v → q.holds tc v m.store f.readAct = true) := by
  intro b q clause hb yes none_ tr
  refine ⟨u, pt.cover, ?_⟩
  intro holds v keys
  obtain ⟨syms, length⟩ := inputs pt asked paths reads b q clause hb yes none_ tr v keys
  rw [← store]
  exact StateProof.Identities.headAnswersAgree σ T tc (heads fn) b j st u a.entry a.store a.history
    v f.readAct q clause pt.wf tr syms length holds

#print axioms atFrame

end Kernel.ArrivalValues.QueryOrigins
