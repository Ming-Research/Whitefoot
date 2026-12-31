module

public import Whitefoot.DescribeProof.Formed.Order
public import Whitefoot.CallProof.Covers
public import Whitefoot.DescribeProof.Returns.Arrival
public import Whitefoot.DescribeProof.Returns.CallerRoots
public import Whitefoot.DescribeProof.Returns.Positions
public import Whitefoot.DescribeProof.Returns.Written
public import Whitefoot.EntryRegions
public import Whitefoot.RowCover
public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.EntryApart
public import Whitefoot.StateProof.Writes.Contents
public import Whitefoot.StateProof.CallAttributed

/-!
# Finding a physical write in the caller's list

The callee's row stands over the write in the store the callee first runs
in (`StandsUnderRow`). Read the row at the callee's first node, where the
state's entry and chapter 9's name the same path (`EntryReadings`). A caller's
row that resolves already checks the types of all observations, including support.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof RegionReads

variable {T : Type} [DecidableEq T] {o : OverlapAt T} {val : Valuation} {s : Store}
  {act : ActId} {e : Entry} {z : Place}
  {ts : List (StepR T)} {x : Sel} {σ : StateSetting}

/-- A region is the declared path of one list of steps. -/
theorem written_steps : ∀ {p q : List RStep} {ds : List DeclaredStep}, p.map declaredStep = ds.map some →
    q.map declaredStep = ds.map some → p = q
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, h' => by rw [← h] at h'; cases h'
  | _ :: _, [], _, h, h' => by rw [← h'] at h; cases h
  | _ :: _, _ :: _, [], h, _ => by cases h
  | a :: p, b :: q, d :: ds, h, h' => by
    simp only [List.map_cons, List.cons.injEq] at h h'
    have head : a = b := declaredStep_injective (by rw [h.1]; rfl) (h.1.trans h'.1.symm)
    rw [head, written_steps h.2 h'.2]

/-- Where nothing was written since, a path that selects places passes no value
that does not fit its type. -/
theorem fits_of_cut {tc : TypeCells T} {X : Sel} (cut : TypedPath.CutAt tc val s s [] x ts)
    (sel : PlacesSeen.SelectsNow tc val s x ts X) (vs : VariantsHeld tc val s x ts) :
    FitsAlong tc val s (Shaped tc) x ts := by
  obtain ⟨k, fits, _, ends⟩ := cut
  rcases ends with whole | none_
  · rw [whole] at fits
    exact fits
  by_cases long : ts.length ≤ k
  · rw [List.take_of_length_le long] at fits
    exact fits
  have stands : ∃ y, StandsFrom tc val s x (ts.take k) y := by
    rcases sel with full | ⟨front, t, lo, hi, z, eq, pre, _⟩
    · obtain ⟨y, h, _⟩ := OwnEntry.stands_take k full
      exact ⟨y, h⟩
    · rw [eq, List.length_append, List.length_singleton] at long
      obtain ⟨y, h, _⟩ := OwnEntry.stands_take k pre
      rw [eq, List.take_append_of_le_length (by omega)]
      exact ⟨y, h⟩
  obtain ⟨y, stands⟩ := stands
  obtain ⟨_, _, _, mem, _⟩ := none_ y (OwnEntry.variants_take k vs) stands.2
  exact absurd mem List.not_mem_nil

/-- The row that the caller resolved covers the edit. Only the captured
contents need agree with the entry store, since binding the parameters
changes the store. -/
theorem listed_place {row : RowRegion} {eval : Term → Option Int} {ty : σ.Ty} {u : T}
    {h : Held} {ps : List Place} {d : FormalReads} {before : Store} {X : Sel} {p : Place}
    (stands : PlacesSeen.SelectsNow o.tc val s x (stepsDuringCall ts) X) (hp : p ∈ X.places)
    (over : p.covers z = true)
    (sel : h.sel? = some x) (mode : heldRange h = d.mode.isSome)
    (contents : captureContents before h = captureContents s h)
    (resolved : row.reached.places σ (fun n => eval (.name n)) ty h (captureContents before h) = some ps)
    (counted : CountedRow σ o.tc d eval val ty u row ts)
    (nat : ∀ n ∈ row.positions, ∃ k : Nat, eval (.name n) = some (k : Int))
    (fits : FitsAlong o.tc val s (Shaped o.tc) x (stepsDuringCall ts))
    (vs : VariantsHeld o.tc val s x (stepsDuringCall ts))
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt s c).isSome = true) :
    ∃ p ∈ ps, p.covers z = true := by
  rw [contents] at resolved
  exact CallAttributed.counted_places counted nat mode sel stands vs fits hp over above resolved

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
    {X : Sel} {p : Place} (stands : PlacesSeen.SelectsNow o.tc val s x (stepsDuringCall ts) X) (hp : p ∈ X.places)
    (over : p.covers z = true)
    (param : ∀ a ∈ params, a.name = e.root → ∀ ty, σ.referent a.ty = some ty →
      a.held.sel? = some x ∧ heldRange a.held = d.mode.isSome ∧
      captureContents before a.held = captureContents s a.held ∧ CountedRow σ o.tc d eval val ty u row ts)
    (nat : ∀ n ∈ row.positions, ∃ k : Nat, eval (.name n) = some (k : Int))
    (same : ∀ n ∈ row.positions,
      contentIndex (evalAll σ v st) (((info.values.lookup n).map st.canon).getD n) = eval (.name n))
    (fits : FitsAlong o.tc val s (Shaped o.tc) x (stepsDuringCall ts))
    (vs : VariantsHeld o.tc val s x (stepsDuringCall ts))
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt s c).isSome = true) :
    ∃ w ∈ callPlaces σ st info v before, w.2.covers z = true := by
  obtain ⟨r, region, _, actual, a, ha, name, ty, t, ps, refers, _, places, listed⟩ :=
    written_places well formed args one mem
  obtain ⟨sel, mode, contents, counted⟩ := param a ha name ty refers
  obtain ⟨called, eq, goes, offsets⟩ :=
    Positions.actual_counted (contentIndex (evalAll σ v st)) body actual counted nat same
  subst region
  obtain ⟨p, hp, covers⟩ := listed_place stands hp over sel mode contents places goes offsets fits vs above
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

/-- The state's entry and chapter 9's of one written path, read at the callee's
first node, count the same offsets. This picks a single written region before
substituting its value arguments in the caller. -/
theorem listed_parameter {K : Type} [TypeSys T] [ContractReads K]
    {st : State σ} {info : CallInfo σ} {v : SValuation} {before : Store}
    {params : List (RootEntry σ.toRelSetting)} {sig : EntrySig σ} {own : Boundary T K}
    {tyOf : T → σ.Ty} {ty : σ.Ty} {t u : T} {rt : Root → Option T} {a : RootEntry σ.toRelSetting}
    (body : σ.rowOp info.callee = none) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, StateProof.CallWrites.chosenTargets st v w = [t] ∧
      rowPlaces σ st v before w.1 t w.2 = some qs)
    (fn : sig.fn = info.callee) (mem : e ∈ own.row) (kind : e.cat = .writes)
    (valid : sig.formed = true) (same : info.sig.params = sig.params)
    (agree : CallViewsAgree info.callee sig tyOf own) (lawful : LawfulCells o.tc)
    (ha : a ∈ params) (key : a.name = e.root) (refers : σ.referent a.ty = some ty)
    (E : StateProof.EntryApart.EntryAt σ o.tc rt val own o s act
      (entryIndex σ sig s params (formalReads σ sig e.root)) (formalReads σ sig e.root) ty t u a.held x)
    (contents : captureContents before a.held = captureContents s a.held)
    (res : o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩))
    {X : Sel} {p : Place} (stands : PlacesSeen.SelectsNow o.tc val s x (stepsDuringCall ts) X) (hp : p ∈ X.places)
    (over : p.covers z = true)
    (vs : VariantsHeld o.tc val s x (stepsDuringCall ts))
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt s c).isSome = true) :
    ∃ w ∈ callPlaces σ st info v before, w.2.covers z = true := by
  obtain ⟨row, written, spelled, _⟩ := entry_write agree formed mem kind
  have hr : row ∈ (formalReads σ sig e.root).writes := by
    refine List.mem_filterMap.mpr ⟨(e.root, row), by rw [fn]; exact written, ?_⟩
    simp
  have inRows : row ∈ (formalReads σ sig e.root).rows := List.mem_append_right _ hr
  obtain ⟨e', _, _, _, spelled', ts', res', goes, counted⟩ := E.listed.rows _ _ E.read row inRows
  have steps : e'.steps = e.steps := written_steps (of_decide_eq_true spelled') (of_decide_eq_true spelled)
  have path : ts' = ts := by
    rw [steps] at res'
    have eq := Option.some.inj (res'.symm.trans res)
    injection eq with eq
    injection eq
  subst path
  have typed := (UnderRow.goes_from (goes_during goes) E.sel E.mode E.elem E.keyed).2
  have fits := fits_of_cut (TypedPath.cut_from (val := val) lawful .none E.fit typed E.comes) stands vs
  have nat := E.counted row inRows
  refine listed_entry (d := formalReads σ sig e.root) (u := t) body well formed args one written stands hp over
    ?_ nat ?_ fits vs above
  · intro other ho key' ty' refers'
    have distinct := (List.nodup_cons.mp args.2.1).2
    have ha' := CallReads.lookup_named distinct ha
    have ho' := CallReads.lookup_named distinct ho
    rw [key] at ha'
    rw [key'] at ho'
    obtain rfl : other = a := Option.some.inj (ho'.symm.trans ha')
    obtain rfl : ty' = ty := Option.some.inj (refers'.symm.trans refers)
    exact ⟨E.sel, E.mode, contents, counted hr⟩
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

/-- Entry copies and just the places selected by their values agree at
readiness. Other roots may have been cleared since argument evaluation. -/
def CopiesAt (before first : Store) (act : ActId) (passed : List (String × Held)) : Prop :=
  ∀ name h, (entryName name, h) ∈ passed →
    first.root? (.binding act (entryName name)) = some h ∧
    ∀ q ∈ heldPlaces h, before.get? q = first.get? q

omit [DecidableEq T] in
theorem copies_bound {cb : Body T} {before first : Store} {passed : List (String × Held)} {id : ActId}
    (bindings : EntryBindings cb before id passed) (stored : first = bindArgs before act passed)
    (roots : ∀ name h, (name, h) ∈ passed → ∀ q ∈ heldPlaces h, ∀ x, q.root ≠ .binding act x) :
    CopiesAt before first act passed := by
  intro name h copy
  rw [stored]
  refine ⟨bindArgs_lookup _ _ _ (bindings.names.symm ▸ bindings.distinct) copy, ?_⟩
  exact fun q hq => (FrameStep.get?_of_root (bindArgs_other before act passed q.root (roots _ _ copy q hq))).symm

/-- Pending releases may separate the installation step from this row.
Use the copy in the ready store to locate the original selected roots. -/
theorem copies_ready {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {w : CallWrites.Ongoing R} {m : Machine P} {before : Store} {passed : List (String × Held)}
    (ready : CallWrites.ReadyArgs w m before passed) : CopiesAt before m.store w.call.act passed := by
  intro name h copy
  refine ⟨ready.root copy, ?_⟩
  intro q hq
  have targets : h.targets = some (heldPlaces h) := by
    cases h with
    | owned => cases hq
    | ref | range => rfl
  obtain ⟨_, _, run, same⟩ := ready.running
  have old := ready.under.passed_old ready.first ready.reached run same (ready.root copy) targets
  exact (FrameStep.get?_of_root (ready.selected copy targets q hq (old.1 q hq))).symm

omit [DecidableEq T] in
private theorem listed_copy {K : Type} [TypeSys T] [ContractReads K]
    {callee : String} {sig : EntrySig σ} {own : Boundary T K} {tyOf : T → σ.Ty}
    {cb : Body T} {before : Store} {passed : List (String × Held)} {id : ActId}
    {name : String} {ty : σ.Ty} {h : Held}
    (agree : CallViewsAgree callee sig tyOf own) (layout : cb.params = own.bodyParams)
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
    (bindings : EntryBindings cb before id passed)
    (param : (name, ty, true) ∈ sig.params) (arg : (name, h) ∈ passed) :
    (entryName name, h) ∈ passed := by
=======
    (bindings : EntryBindings cb before id passed) (stored : first = bindArgs before act passed)
    (param : (name, ty, true) ∈ sig.params) (arg : (name, h) ∈ passed)
    (away : ∀ q ∈ heldPlaces h, ∀ x, q.root ≠ .binding act x) :
    first.root? (.binding act (entryName name)) = some h ∧ FramesAlike.HeldAgree before first h := by
>>>>>>> de7dcff8b2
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
  exact copy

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
      FramesAlike.HeldAgree a1.store store h := by
  intro S name ref h ty rty lookup refers tp content
  obtain ⟨_, captures, kept⟩ := gives.references v hv cov name ref h ty rty lookup content tp refers
  obtain ⟨p, typed⟩ := captures sig signature
  exact ⟨⟨p, (write_capture typed kept).1⟩, kept⟩

open CallProof

/-- What the node at which `A` stands in `m` reads of each parameter's regions, with
the argument each parameter was given (`EntryAt`). -/
def EntryReadings {K P C : Type} [TypeSys T] [ContractReads K] [Code C P]
    (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) (m : Machine P) (A : ActId)
    (sig : EntrySig σ) (params : List (RootEntry σ.toRelSetting)) : Prop :=
  ∀ s y fr fn i f b, RunningFrame c env m s y fr → fr.act = A → AtNode prog r fr.point fn i f b →
    LawfulCells (r.states fn i).tc ∧ ∃ rt, ∀ ref d, (ref, d) ∈ (entryRoots σ sig).known →
      ∃ a ty t u x, params.find? (fun y => y.name == d.parameter) = some a ∧ σ.referent a.ty = some ty ∧
        StateProof.EntryApart.EntryAt σ (r.states fn i).tc rt (r.val m fr) f.boundary (r.states fn i) m.store A
          (entryIndex σ sig m.store params d) d ty t u a.held x

/-- Use the declaration and bindings of the frame that began the call.
The birth at step j identifies the function. Read its row at index k
after any pending work. The caller supplies the surviving roots Z. -/
theorem listed_at {K P C : Type} [TypeSys T] [ContractReads K] [Code C P]
    {prog : Prog T K} {c : C} {r : Realization T P} {env : Env} {ms : Nat → Machine P}
    {p j k : Nat} {s₀ s₁ : StrandId} {caller y₀ : Strand P} {g first : Frame P}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    {st : State σ} {info : CallInfo σ} {v : SValuation} {a1 : ArrivalAt σ}
    {params : List (RootEntry σ.toRelSetting)} {sig : EntrySig σ}
    (facts : CallProof.RowPremises prog c r env ms p)
    (begins : BeginsAt c env (ms j) s₀ caller g (ms (j + 1)) first.act)
    (after : j < k) (bound : k ≤ p)
    (entryFrame : RunningFrame c env (ms k) s₁ y₀ first) (node : AtNode prog r first.point fn i f b)
    (Z : Root → Prop)
    (body : σ.rowOp info.callee = none) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, StateProof.CallWrites.chosenTargets st v w = [t] ∧
      rowPlaces σ st v a1.store w.1 t w.2 = some qs)
    (name : sig.fn = info.callee)
    (valid : sig.formed = true) (sameParams : info.sig.params = sig.params)
    {tyOf : T → σ.Ty} (agree : CallViewsAgree info.callee sig tyOf f.boundary)
    {cb : Body T} {store : Store} {id : ActId} {passed : List (String × Held)}
    (layout : cb.params = f.boundary.bodyParams) (bindings : EntryBindings cb store id passed)
    (copies : CopiesAt store (ms k).store first.act passed)
    (actual : ∀ a ∈ params, (a.name, a.held) ∈ passed)
    (captures : ∀ name ref h ty rty, info.refs.lookup name = some ref →
      σ.referent ty = some rty → st.tyOf (st.canon ref) = some ty →
      contentIn (evalAll σ v st) (st.canon ref) = some h →
      (∃ p, captureTyped σ rty (sig.ranges.lookup name) a1.store p h = true) ∧
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
      StoresAlike.HeldAgree a1.store store h)
    (reads : EntryReadings c env prog r (ms k) first.act sig params) :
    ListedAt (fun d => (StandsUnderRow c env prog r (ms k) first.act d ∧
      ParentsThere (ms k).store d) ∧ Z d.root ∧
=======
      FramesAlike.HeldAgree a1.store store h)
    (reads : EntryReadings c env prog r (ms (j + 1)) k.act sig params) :
    ListedAt (fun d => (StandsUnderRow c env prog r (ms (j + 1)) k.act d ∧
      ParentsThere (ms (j + 1)).store d) ∧ KeptRoot s₁ under.holding k.act d.root ∧
>>>>>>> de7dcff8b2
      ∀ x, d.root ≠ .constant x) st info a1 v := by
  rintro d ⟨⟨⟨s, y, fr, gn, n, gf, gb, run, same, at_, e, mem, write, ts, path, x, root, vs, X, stands, p', hp, over⟩,
    above⟩, _, _⟩
  have jt := Nat.lt_of_lt_of_le after bound
  have began := (facts.known bound run at_).1
  rw [same] at began
  obtain rfl : gn = fn := Began.same facts.run begins jt began bound
    (facts.known bound entryFrame node).1 bound
  obtain rfl := Option.some.inj (at_.fn.symm.trans node.fn)
  obtain ⟨lawful, _, reads⟩ := reads _ _ _ _ _ _ _ run same at_
  obtain ⟨known, a, ha, key, param, ref, ty, lookup, refers, tp, held⟩ :=
    written_formal agree formed args valid sameParams mem write
  obtain ⟨a', ty', t, u, x', found, refers', E⟩ := reads _ _ known
  have found : params.find? (fun y => y.name == e.root) = some a' := found
  have ha' := CallReads.lookup_named (List.nodup_cons.mp args.2.1).2 ha
  rw [key] at ha'
  obtain rfl : a' = a := Option.some.inj (found.symm.trans ha')
  obtain rfl : ty' = ty := Option.some.inj (refers'.symm.trans refers)
  obtain rfl : x' = x := Option.some.inj (E.root.symm.trans root)
  have arg := actual _ ha
  rw [key] at arg
  have saved := (copies _ _ (listed_copy agree layout bindings param arg)).2
  obtain ⟨_, equal⟩ := captures _ _ _ _ _ lookup refers tp held
  exact listed_parameter body well formed args one name mem write valid sameParams agree lawful ha key refers E
    (captureContents_agree _ fun q hq => (equal q hq).trans (saved q hq)) path stands hp over vs above

end Kernel.DescribeProof.Returns
