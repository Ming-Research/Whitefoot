import Whitefoot.DescribeProof.Formed.Order
import Whitefoot.CallProof.Covers
import Whitefoot.DescribeProof.Returns.Arrival
import Whitefoot.DescribeProof.Returns.CallerRoots
import Whitefoot.DescribeProof.Returns.Positions
import Whitefoot.DescribeProof.Returns.Written
import Whitefoot.EntryRegions
import Whitefoot.RowCover
import Whitefoot.StateProof.Entry
import Whitefoot.StateProof.Writes.Contents
import Whitefoot.StateProof.CallAttributed

/-!
# Finding a physical write in the caller's list

Take the full cut of the callee's write in its entry store. For writes
the cut names only the path itself. A successfully resolved caller row
already checks the types of all observations, including support.
-/

namespace Kernel.DescribeProof.Returns

open StateProof RegionReads

variable {T : Type} [DecidableEq T] {o : OverlapAt T} {val : Valuation} {s : Store}
  {act : ActId} {targets : Nat × String → Option Sel} {e : Entry} {z : Place}
  {ts : List (StepR T)} {x : Sel} {σ : StateSetting}

private theorem full_write (hit : o.CoversDuring val s act targets true ⟨.refParam e.root, e.steps⟩ z)
    (res : o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩))
    (root : rootSel s act (.refParam e.root) = some x) :
    ∃ y, walkFrom o.tc val s (some x) (stepsDuringCall ts) = some y ∧
      ∃ p ∈ y.places, p.covers z = true := by
  obtain ⟨l, mem, y, hy, under⟩ := hit e.steps.length (Nat.le_refl _)
  change l ∈ o.reached true ⟨.refParam e.root, e.steps.take e.steps.length⟩ at mem
  rw [List.take_length, OverlapAt.reached, res] at mem
  have eq : l = .path ⟨.refParam e.root, ts⟩ := List.mem_singleton.mp mem
  subst l
  refine ⟨y, ?_, under⟩
  rw [← root]
  exact hy

/-- The row that the caller resolved covers the edit. Only the captured
contents need agree with the entry store, since binding the parameters
changes the store. -/
theorem listed_place {row : RowRegion} {eval : Term → Option Int} {ty : σ.Ty} {u : T}
    {h : Held} {ps : List Place} {d : FormalReads} {before : Store}
    (hit : o.CoversDuring val s act targets true ⟨.refParam e.root, e.steps⟩ z)
    (res : o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩))
    (root : rootSel s act (.refParam e.root) = some x)
    (sel : h.sel? = some x) (mode : heldRange h = d.mode.isSome)
    (contents : captureContents before h = captureContents s h)
    (resolved : row.reached.places σ (fun n => eval (.name n)) ty h (captureContents before h) = some ps)
    (counted : CountedRow σ o.tc d eval val ty u row ts)
    (nat : ∀ n ∈ row.positions, ∃ k : Nat, eval (.name n) = some (k : Int))
    (fits : FitsAlong o.tc val s (Shaped o.tc) x (stepsDuringCall ts))
    (held : stepsHeld o.tc val s x (stepsDuringCall ts) = true)
    (vs : VariantsHeld o.tc val s x (stepsDuringCall ts))
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt s c).isSome = true) :
    ∃ p ∈ ps, p.covers z = true := by
  rw [contents] at resolved
  obtain ⟨y, walk, p, hp, cov⟩ := full_write hit res root
  exact CallAttributed.counted_places counted nat mode sel (.inl ⟨held, walk⟩) vs fits hp cov above resolved

/-- A write counted at the callee's entry has a covering place in the
caller's list. Use the very row counted for this path, since a different
entry of the same parameter can have different position arguments. -/
theorem listed_entry {st : State σ} {info : CallInfo σ} {v : SValuation} {before : Store}
    {params : List (RootEntry σ.toRelSetting)} {d : FormalReads} {u : T}
    {row : RowRegion} {eval : Term → Option Int}
    (body : σ.rowOp info.callee = none) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, StateProof.CallWrites.chosenTargets st v w = [t] ∧
      rowPlaces σ st v before w.1 t w.2 = some qs)
    (mem : (e.root, row) ∈ σ.rowWrites info.callee)
    (hit : o.CoversDuring val s act targets true ⟨.refParam e.root, e.steps⟩ z)
    (res : o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩))
    (root : rootSel s act (.refParam e.root) = some x)
    (param : ∀ a ∈ params, a.name = e.root → ∀ ty, σ.referent a.ty = some ty →
      a.held.sel? = some x ∧ heldRange a.held = d.mode.isSome ∧
      captureContents before a.held = captureContents s a.held ∧ CountedRow σ o.tc d eval val ty u row ts)
    (nat : ∀ n ∈ row.positions, ∃ k : Nat, eval (.name n) = some (k : Int))
    (same : ∀ n ∈ row.positions,
      contentIndex (evalAll σ v st) (((info.values.lookup n).map st.canon).getD n) = eval (.name n))
    (fits : FitsAlong o.tc val s (Shaped o.tc) x (stepsDuringCall ts))
    (held : stepsHeld o.tc val s x (stepsDuringCall ts) = true)
    (vs : VariantsHeld o.tc val s x (stepsDuringCall ts))
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt s c).isSome = true) :
    ∃ w ∈ callPlaces σ st info v before, w.2.covers z = true := by
  obtain ⟨r, region, _, actual, a, ha, name, ty, t, ps, refers, _, places, listed⟩ :=
    written_places well formed args one mem
  obtain ⟨sel, mode, contents, counted⟩ := param a ha name ty refers
  obtain ⟨called, eq, goes, offsets⟩ :=
    Positions.actual_counted (contentIndex (evalAll σ v st)) body actual counted nat same
  subst region
  obtain ⟨p, hp, covers⟩ := listed_place hit res root sel mode contents places goes offsets fits held vs above
  exact ⟨(t.root, p), listed p hp, covers⟩

private theorem path_keys {values : List (String × String)} {canon : String → String} {p q : SPath}
    (ok : p.mapM (fun s => match s with
      | .index n => ((values.lookup n).map canon).map SStep.index
      | s => some s) = some q) :
    ∀ n ∈ p.subscripts, ∃ x, values.lookup n = some x := by
  intro n hn
  obtain ⟨s, hs, eq⟩ := List.mem_filterMap.mp hn
  cases s with
  | index y =>
    obtain rfl : y = n := Option.some.inj eq
    obtain ⟨_, found⟩ := Formed.mapM_some _ p q ok _ hs
    obtain ⟨_, mapped, _⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨x, lookup, _⟩ := Option.map_eq_some_iff.mp mapped
    exact ⟨x, lookup⟩
  | _ => cases eq

/-- Substitution cannot succeed by leaving a missing position unchanged. -/
private theorem position_key {info : CallInfo σ} {canon : String → String} {name r : String}
    {row actual : RowRegion} (ok : info.actualWrite canon (name, row) = some (r, actual)) :
    ∀ n ∈ row.positions, ∃ x, info.values.lookup n = some x := by
  obtain ⟨path, part, suffix⟩ := row
  unfold CallInfo.actualWrite at ok
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨q, hq, rest⟩ := Option.bind_eq_some_iff.mp rest
  intro n hn
  rw [RowRegion.positions, List.mem_append, List.mem_append] at hn
  rcases hn with (front | middle) | back
  · exact path_keys (values := info.values) (canon := canon) (p := path) hp n front
  · cases part with
    | interval a b =>
      cases ha : info.values.lookup a <;> cases hb : info.values.lookup b <;> simp [ha, hb] at rest
      simp only [List.mem_cons, List.not_mem_nil, or_false] at middle
      rcases middle with rfl | rfl
      · exact ⟨_, ha⟩
      · exact ⟨_, hb⟩
    | page a | segment a =>
      cases ha : info.values.lookup a <;> simp [ha] at rest
      obtain rfl : n = a := List.mem_singleton.mp middle
      exact ⟨_, ha⟩
    | _ => cases middle
  · exact path_keys (values := info.values) (canon := canon) (p := suffix) hq n back

private theorem position_local {st : State σ} {info : CallInfo σ} {v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {sig : EntrySig σ} {name : String} {row : RowRegion}
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (valid : sig.formed = true) (same : info.sig.params = sig.params)
    (written : (name, row) ∈ σ.rowWrites info.callee) (n : String) (hn : n ∈ row.positions) :
    σ.constant n = none := by
  obtain ⟨_, _, actual, _⟩ := (Extend.callFormed_of formed).writes _ written
  obtain ⟨_, lookup⟩ := position_key actual n hn
  obtain ⟨a, ha, eq⟩ := named_argument (name := n) formed args
    (List.mem_append_left _ (List.mem_map.mpr ⟨_, mem_of_lookup _ lookup, rfl⟩))
  have mem : (a.name, a.ty) ∈ info.ctx.params := by
    rw [← args.1]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  have param : (a.name, a.ty, (σ.referent a.ty).isSome) ∈ sig.params := by
    rw [← same]
    exact List.mem_map.mpr ⟨_, mem, rfl⟩
  rw [← eq]
  exact Option.isNone_iff_eq_none.mp ((params_apart valid).2.2 _ param).1

/-- A position read as an integer from the entry arguments must come
from a value argument. Its caller name is the one substitution uses. -/
theorem position_value {st : State σ} {info : CallInfo σ} {v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {sig : EntrySig σ} {d : FormalReads}
    {n : String} {z : Int} (args : ReturnArgs σ st info v params) (localName : σ.constant n = none)
    (read : entryIndex σ sig s params d (.name n) = some z) :
    contentIndex (evalAll σ v st) (((info.values.lookup n).map st.canon).getD n) = some z := by
  let memo := params.map fun a => (entryVerName a.name, some a.held)
  have found : contentIndex memo (entryVerName n) = some z := frozen_name localName read
  unfold contentIndex contentValue contentIn at found
  cases look : memo.lookup (entryVerName n) with
  | none => rw [look] at found; cases found
  | some value =>
    obtain ⟨a, mem, eq⟩ := List.mem_map.mp (show (_, _) ∈ memo from RelSubst.mem_of_lookup look)
    have name : a.name = n := entryVerName_inj (congrArg Prod.fst eq)
    have same : some a.held = value := congrArg Prod.snd eq
    rw [look, ← same] at found
    rcases (args.2.2 a mem).2 with ⟨x, _, arg, _, held, _⟩ | ⟨_, _, _, _, _, _, ref⟩
    · rw [← name, arg]
      change contentIndex _ (st.canon x) = some z
      unfold contentIndex contentValue
      rw [held]
      exact found
    · rcases ref with ⟨_, _, ref⟩ | ⟨_, _, _, ref⟩ <;> rw [ref] at found <;> cases found

/-- Use the reverse direction of the parameter comparison at the node
that witnesses coverage. This picks a single written region before
substituting its value arguments in the caller. -/
theorem listed_parameter {K : Type} [TypeSys T] [ContractReads K]
    {st : State σ} {info : CallInfo σ} {v : SValuation} {before : Store}
    {params : List (RootEntry σ.toRelSetting)} {sig : EntrySig σ} {own : Boundary T K}
    {ty : σ.Ty} {u : T} {r : String}
    (body : σ.rowOp info.callee = none) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, StateProof.CallWrites.chosenTargets st v w = [t] ∧
      rowPlaces σ st v before w.1 t w.2 = some qs)
    (fn : sig.fn = info.callee) (mem : e ∈ own.row) (kind : e.cat = .writes)
    (known : (r, formalReads σ sig e.root) ∈ (entryRoots σ sig).known)
    (positions : EntryPositionsRead σ own o val sig params s)
    (valid : sig.formed = true) (same : info.sig.params = sig.params)
    (listed : ParameterListed σ o.tc own o (formalReads σ sig e.root) ty u)
    (hit : o.CoversDuring val s act targets true ⟨.refParam e.root, e.steps⟩ z)
    (res : o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩))
    (root : rootSel s act (.refParam e.root) = some x)
    (param : ∀ a ∈ params, a.name = e.root → ∀ t, σ.referent a.ty = some t →
      a.held.sel? = some x ∧ heldRange a.held = (sig.ranges.lookup e.root).isSome ∧
      captureContents before a.held = captureContents s a.held ∧ t = ty)
    (fits : FitsAlong o.tc val s (Shaped o.tc) x (stepsDuringCall ts))
    (held : stepsHeld o.tc val s x (stepsDuringCall ts) = true)
    (vs : VariantsHeld o.tc val s x (stepsDuringCall ts))
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt s c).isSome = true) :
    ∃ w ∈ callPlaces σ st info v before, w.2.covers z = true := by
  have cover : (true, (⟨.refParam e.root, e.steps⟩ : CodePath)) ∈ comparedCovers own := by
    have h := CallProof.row_cover mem
    rw [kind] at h
    exact h
  obtain ⟨row, hr, counted⟩ := listed.counted _ _ (positions.positions r _ known) _ _ cover res
  have written : (e.root, row) ∈ σ.rowWrites info.callee := by
    rw [← fn]
    obtain ⟨⟨y, p⟩, hp, eq⟩ := List.mem_filterMap.mp hr
    change (if y == e.root then some p else none) = some row at eq
    split at eq
    · rename_i yes
      rw [← eq_of_beq yes, ← Option.some.inj eq]
      exact hp
    · cases eq
  have nat := positions.counted r _ known row (List.mem_append_right _ hr)
  refine listed_entry (d := formalReads σ sig e.root) (u := u) body well formed args one written hit res root
    ?_ nat ?_ fits held vs above
  · intro a ha name t refers
    obtain ⟨sel, mode, contents, rfl⟩ := param a ha name t refers
    exact ⟨sel, mode, contents, counted⟩
  · intro n hn
    obtain ⟨k, read⟩ := nat n hn
    exact (position_value args (position_local formed args valid same written n hn) read).trans read.symm

omit [DecidableEq T] in
/-- The written reference belongs to the actual entry signature. Recover
its argument and the name of the entry copy before choosing any node. -/
theorem written_formal {K : Type} [TypeSys T] [ContractReads K]
    {st : State σ} {info : CallInfo σ} {v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {sig : EntrySig σ} {own : Boundary T K}
    {tyOf : T → σ.Ty} (agree : CallViewsAgree info.callee sig tyOf own)
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (valid : sig.formed = true) (same : info.sig.params = sig.params)
    (mem : e ∈ own.row) (kind : e.cat = .writes) :
    (referentName e.root, formalReads σ sig e.root) ∈ (entryRoots σ sig).known ∧
    ∃ a ∈ params, a.name = e.root ∧ (e.root, a.ty, true) ∈ sig.params ∧
      ∃ r ty, info.refs.lookup e.root = some r ∧ σ.referent a.ty = some ty ∧
        st.tyOf (st.canon r) = some a.ty ∧ contentIn (evalAll σ v st) (st.canon r) = some a.held := by
  obtain ⟨_, _, _, r, _, ref, _⟩ := entry_write agree formed mem kind
  obtain ⟨a, ha, name, ty, refers, tp, held⟩ := reference_entry formed args ref
  have inCtx : (e.root, a.ty) ∈ info.ctx.params := by
    rw [← args.1, ← name]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  have param : (e.root, a.ty, true) ∈ sig.params := by
    rw [← same]
    refine List.mem_map.mpr ⟨_, inCtx, ?_⟩
    change (e.root, a.ty, (σ.referent a.ty).isSome) = _
    rw [refers]
    rfl
  refine ⟨?_, a, ha, name, param, r, ty, ref, refers, tp, held⟩
  rw [(entryRoots_shape valid).known]
  exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_reverse.mpr param, rfl⟩, rfl⟩

omit [DecidableEq T] in
/-- A call binds every reference parameter twice. Both bindings contain
the argument itself, and neither changes what it refers to. -/
private theorem listed_copy {K : Type} [TypeSys T] [ContractReads K]
    {callee : String} {sig : EntrySig σ} {own : Boundary T K} {tyOf : T → σ.Ty}
    {cb : Body T} {before first : Store} {passed : List (String × Held)} {id : ActId}
    {name : String} {ty : σ.Ty} {h : Held}
    (agree : CallViewsAgree callee sig tyOf own) (layout : cb.params = own.bodyParams)
    (bindings : EntryBindings cb before id passed) (stored : first = bindArgs before act passed)
    (param : (name, ty, true) ∈ sig.params) (arg : (name, h) ∈ passed)
    (away : ∀ q ∈ heldPlaces h, ∀ x, q.root ≠ .binding act x) :
    first.root? (.binding act (entryName name)) = some h ∧ StoresAlike.HeldAgree before first h := by
  have named : name ∈ own.params.map (·.name) := by
    rw [← agree.params]
    exact List.mem_map.mpr ⟨_, param, rfl⟩
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp named
  have mode : (p.mode != .owned) = true := (agree.modes _ param p hp eq.symm).symm
  have ref : (name, p.type, BindMode.ref) ∈ cb.params := by
    rw [layout]
    refine List.mem_map.mpr ⟨p, hp, ?_⟩
    have ne : ¬ (p.mode == .owned) = true := by
      intro owned
      simp [bne, owned] at mode
    simp only [eq, ite_eq_right ne]
  obtain ⟨v, plain, copy, _⟩ := entry_pair bindings.names bindings.copies ref
  have same := Option.some.inj ((bindings.lookup plain).symm.trans (bindings.lookup arg))
  subst v
  rw [stored]
  refine ⟨bindArgs_lookup _ _ _ (bindings.names.symm ▸ bindings.distinct) copy, ?_⟩
  exact fun q hq => (FrameStep.get?_of_root (bindArgs_other before act passed q.root (away q hq))).symm

/-- Transport the capture for the signature actually entered back to
the argument arrival, before any vacated destination was cleared. -/
theorem passed_capture {R : Reader} {src : SourceProgram} {entry : SourcePt}
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a a1 : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop} {store : Store}
    {passed : List (String × Held)} {sig : EntrySig (R.setting src)} {v : SValuation}
    (gives : ArgumentsPassed R src st before info a inputs store entry passed a1 args)
    (signature : R.SignatureOf src entry info.callee sig) (hv : args v)
    (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v) :
    let S := st.applyAll before
    ∀ name ref h ty rty, info.refs.lookup name = some ref →
      (R.setting src).referent ty = some rty → S.tyOf (S.canon ref) = some ty →
      contentIn (evalAll (R.setting src) v S) (S.canon ref) = some h →
      (∃ p, captureTyped (R.setting src) rty (sig.ranges.lookup name) a1.store p h = true) ∧
      StoresAlike.HeldAgree a1.store store h := by
  intro S name ref h ty rty lookup refers tp content
  obtain ⟨_, captures, kept⟩ := gives.references v hv cov name ref h ty rty lookup content tp refers
  obtain ⟨p, typed⟩ := captures sig signature
  exact ⟨⟨p, (write_capture typed kept).1⟩, kept⟩

open CallProof

/-- Readings needed at the nodes whose writes are covered during the call. -/
def WriteReadings {K P C : Type} [TypeSys T] [ContractReads K] [Code C P]
    (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) (ms : Nat → Machine P)
    (j last : Nat) (s₁ : StrandId) (under : Strand P) (k : Frame P)
    (fn : String) (f : Fn T K) (b : BodyView T) (sig : EntrySig σ)
    (params : List (RootEntry σ.toRelSetting)) : Prop :=
    ∀ q, j < q → q ≤ last → ∀ s y fr n,
      RunningFrame c env (ms q) s y fr → fr.act = k.act → AtNode prog r fr.point fn n f b →
      let o := r.states fn n
      let val := r.val (ms q) fr
      let first := (ms (j + 1)).store
      EntryPositionsRead σ f.boundary o val sig params first ∧
      ∀ e ∈ f.boundary.row, e.cat = .writes → ∀ ts offset, EntryAt o e ts offset →
        ∀ d, o.CoversDuring val first k.act (r.targets (ms q) fr) true ⟨.refParam e.root, e.steps⟩ d →
        ParentsThere first d → KeptRoot s₁ under.holding k.act d.root → (∀ x, d.root ≠ .constant x) →
        ∀ x, rootSel first k.act (.refParam e.root) = some x →
        ∀ t ty, (e.root, t, true) ∈ sig.params → σ.referent t = some ty →
        (∃ u, ParameterListed σ o.tc f.boundary o (formalReads σ sig e.root) ty u) ∧
        FitsAlong o.tc val first (Shaped o.tc) x (stepsDuringCall ts) ∧
        stepsHeld o.tc val first x (stepsDuringCall ts) = true ∧
        VariantsHeld o.tc val first x (stepsDuringCall ts)

/-- The node witnessing a write may precede the return node. Both
belong to the function begun by this call. Read the path at the
witnessing node, but select its root and parts in the entry store. -/
theorem listed_at {K P C : Type} [TypeSys T] [ContractReads K] [Code C P]
    {prog : Prog T K} {c : C} {r : Realization T P} {env : Env} {ms : Nat → Machine P}
    {p j last : Nat} {s₀ s₁ : StrandId} {caller under : Strand P} {g k : Frame P}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    {st : State σ} {info : CallInfo σ} {v : SValuation} {a1 : ArrivalAt σ}
    {params : List (RootEntry σ.toRelSetting)} {sig : EntrySig σ}
    (facts : CallProof.RowPremises prog c r env ms p)
    (begins : BeginsAt c env (ms j) s₀ caller g (ms (j + 1)) k.act)
    (after : j < last) (bound : last < p)
    (endFrame : RunningFrame c env (ms last) s₁ under k) (node : AtNode prog r k.point fn i f b)
    (body : σ.rowOp info.callee = none) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, StateProof.CallWrites.chosenTargets st v w = [t] ∧
      rowPlaces σ st v a1.store w.1 t w.2 = some qs)
    (name : sig.fn = info.callee)
    (valid : sig.formed = true) (sameParams : info.sig.params = sig.params)
    {tyOf : T → σ.Ty} (agree : CallViewsAgree info.callee sig tyOf f.boundary)
    {cb : Body T} {store : Store} {id : ActId} {passed : List (String × Held)}
    (layout : cb.params = f.boundary.bodyParams) (bindings : EntryBindings cb store id passed)
    (stored : (ms (j + 1)).store = bindArgs store k.act passed)
    (actual : ∀ a ∈ params, (a.name, a.held) ∈ passed)
    (roots : ∀ name h, (name, h) ∈ passed → ∀ q ∈ heldPlaces h, KeptRoot s₁ under.holding k.act q.root)
    (captures : ∀ name ref h ty rty, info.refs.lookup name = some ref →
      σ.referent ty = some rty → st.tyOf (st.canon ref) = some ty →
      contentIn (evalAll σ v st) (st.canon ref) = some h →
      (∃ p, captureTyped σ rty (sig.ranges.lookup name) a1.store p h = true) ∧
      StoresAlike.HeldAgree a1.store store h)
    (matched : WriteReadings c env prog r ms j last s₁ under k fn f b sig params) :
    ListedAt (fun d => (RowCovers c env prog r ms last k.act (ms (j + 1)).store true d ∧
      ParentsThere (ms (j + 1)).store d) ∧ KeptRoot s₁ under.holding k.act d.root ∧
      ∀ x, d.root ≠ .constant x) st info a1 v := by
  rintro d ⟨⟨⟨q, s, y, fr, gn, n, gf, gb, le, run, same, at_, e, mem, write, hit⟩, above⟩, kept, mutableRoot⟩
  have upto := Nat.le_of_lt bound
  have qp := Nat.le_trans le upto
  have jt := Nat.lt_trans after bound
  have began := (facts.known qp run at_).1
  have alloc := running_allocated run
  rw [same] at began alloc
  have later := begun_later facts.run begins jt .self qp alloc
  obtain rfl : gn = fn := Began.same facts.run begins jt began qp (facts.known upto endFrame node).1 upto
  obtain rfl := Option.some.inj (at_.fn.symm.trans node.fn)
  obtain rfl := Option.some.inj (at_.body.symm.trans node.body)
  obtain ⟨ts, offset, path⟩ := facts.entry qp run at_ mem
  obtain ⟨x, root, _⟩ := entry_root path hit
  obtain ⟨positions, each⟩ := matched q later le s y fr n run same at_
  obtain ⟨known, a, ha, key, param, ref, ty, lookup, refers, tp, held⟩ :=
    written_formal agree formed args valid sameParams mem (write rfl)
  have arg := actual a ha
  rw [key] at arg
  obtain ⟨copy, saved⟩ := listed_copy agree layout bindings stored param arg
    (fun q hq => (roots _ _ arg q hq).2)
  obtain ⟨⟨_, typed⟩, equal⟩ := captures _ _ _ _ _ lookup refers tp held
  obtain ⟨⟨_, listed⟩, fits, stands, vs⟩ :=
    each e mem (write rfl) ts offset path d hit above kept mutableRoot x root a.ty ty param refers
  refine listed_parameter body well formed args one name mem (write rfl) known positions
    valid sameParams listed hit path.whole root ?_ fits stands vs above
  intro other ho key' t ht
  have distinct := (List.nodup_cons.mp args.2.1).2
  have ha' := CallReads.lookup_named distinct ha
  have ho' := CallReads.lookup_named distinct ho
  rw [key] at ha'
  rw [key'] at ho'
  have eq : other = a := Option.some.inj (ho'.symm.trans ha')
  subst other
  refine ⟨?_, ?_, captureContents_agree _ (fun q hq => (equal q hq).trans (saved q hq)),
    Option.some.inj (ht.symm.trans refers)⟩
  · rw [rootSel, copy] at root
    cases h : a.held <;> rw [h] at root <;> exact root
  · have mode := Writes.capture_mode typed
    cases h : a.held <;> rw [h] at mode <;> exact mode

end Kernel.DescribeProof.Returns
