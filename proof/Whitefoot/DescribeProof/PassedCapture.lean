module

public import Whitefoot.OwnProofs.PassedFits
public import Whitefoot.DescribeProof.EntryFrame
public import Whitefoot.DescribeProof.ClauseReads.PassedTyped
public import Whitefoot.DescribeProof.ClauseReads.Shape

/-!
# What a reference argument holds at a call (part L8)

Chapter 7 gives a fit at every selected place, including descriptor words.
For a range, its distinct slots are also pairwise apart. The element type
comes from the range type even when no slot was selected.
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof

/-- Each reference listed by the call is among the arguments of the row.
The distinct keys have the same count as the parameters, and every
parameter has a key, so no extra reference can be listed. -/
theorem passed_binding {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {args : List (String × Held)}
    (formed : info.argumentsFormed st = true) (ret : ReturnArgs σ st info v params)
    (bound : ∀ e ∈ params, (e.name, e.held) ∈ args) {x r : String} {h : Held} {ty : σ.Ty}
    (ref : info.refs.lookup x = some r) (content : contentIn (evalAll σ v st) (st.canon r) = some h)
    (type : st.tyOf (st.canon r) = some ty) :
    (x, ty) ∈ info.ctx.params ∧ (x, h) ∈ args ∧ h.targets.isSome = true := by
  have names := (EntryFrame.given formed ret).1
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, keys⟩, count⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := formed
  have key : x ∈ info.refs.map (·.1) := List.mem_map.2 ⟨_, mem_of_lookup _ ref, rfl⟩
  have named : x ∈ params.map (·.name) := by
    refine CallReads.nodup_full _ (info.values.map (·.1) ++ info.refs.map (·.1))
      (List.nodup_cons.1 ret.2.1).2 ?_ ?_ _ (List.mem_append.2 (.inr key))
    · intro y hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
      rcases (ret.2.2 e he).2 with ⟨_, _, val, _⟩ | ⟨_, _, sel, _⟩
      · exact List.mem_append.2 (.inl (List.mem_map.2 ⟨_, mem_of_lookup _ val, rfl⟩))
      · exact List.mem_append.2 (.inr (List.mem_map.2 ⟨_, mem_of_lookup _ sel, rfl⟩))
    · rw [names, beq_iff_eq.1 count]
      exact Nat.le_refl _
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 named
  rcases (ret.2.2 e he).2 with ⟨_, _, val, _⟩ | ⟨_, _, sel, held, ty', _, shape⟩
  · exact absurd key (CallReads.nodup_apart (of_decide_eq_true keys) _
      (List.mem_map.2 ⟨_, mem_of_lookup _ val, rfl⟩))
  cases Option.some.inj (sel.symm.trans ref)
  cases Option.some.inj (held.symm.trans content)
  cases Option.some.inj (ty'.symm.trans type)
  rw [← ret.1]
  refine ⟨List.mem_map.2 ⟨e, he, rfl⟩, bound e he, ?_⟩
  rcases shape with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ <;> rw [eq] <;> rfl

/-- The extra bindings in the row are precisely entry copies of reference
parameters. This argument uses the same binding order for calls and starts. -/
theorem passed_names {Ty : Type} {b : Body Ty} {args : List (String × Held)} {names : List String}
    (bound : args.map Prod.fst = b.boundNames) (params : b.params.map Prod.fst = names) :
    ∀ a ∈ args, ∃ x ∈ names, a.1 = x ∨ a.1 = entryName x := by
  intro a ha
  have key : a.1 ∈ b.boundNames := bound ▸ List.mem_map_of_mem (f := Prod.fst) ha
  rw [← params]
  unfold Body.boundNames at key
  rcases List.mem_append.1 key with direct | copy
  · exact ⟨_, direct, .inl rfl⟩
  · obtain ⟨p, hp, eq⟩ := List.mem_map.1 copy
    exact ⟨p.1, List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩, .inr eq.symm⟩

/-- A reference of a listed call must be passed by a call or transfer. A starting row checks all its arguments are owned values. -/
theorem reference_call {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {s : StrandId}
    {f : Frame SourcePt} {st : State (R.setting src)} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    {store : Store} {events : List RowEvent} {c : Control SourcePt} {args : List (String × Held)}
    {reach : StrandReach}
    (ran : execRow reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (passed : c.passed = some args)
    (given : ArgumentsGiven R src m s f st before info a inputs store events c a1 values)
    (formed : info.argumentsFormed (st.applyAll before) = true)
    {v : SValuation} (hv : values v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {x r : String} {h : Held} {ty : (R.setting src).Ty} (ref : info.refs.lookup x = some r)
    (content : contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon r) = some h)
    (type : (st.applyAll before).tyOf ((st.applyAll before).canon r) = some ty) :
    (x, ty) ∈ info.ctx.params ∧ (x, h) ∈ args ∧ h.targets.isSome = true ∧
      ((∃ entry dests resume, c = .call entry args dests resume) ∨
       ∃ entry rel, c = .tail entry args rel) := by
  cases c with
  | call entry xs dests resume =>
    cases passed
    obtain ⟨_, ret, bound⟩ := given.2.2.2.2.2 v hv covers
    obtain ⟨param, mem, targets⟩ := passed_binding formed ret bound ref content type
    exact ⟨param, mem, targets, .inl ⟨entry, dests, resume, rfl⟩⟩
  | tail entry xs rel =>
    cases passed
    obtain ⟨_, ret, bound⟩ := given.2.2.2.2.2 v hv covers
    obtain ⟨param, mem, targets⟩ := passed_binding formed ret bound ref content type
    exact ⟨param, mem, targets, .inr ⟨entry, rel, rfl⟩⟩
  | start entry xs dest next walk =>
    cases passed
    obtain ⟨_, ret, bound⟩ := given.2.2.2.2.2 v hv covers
    obtain ⟨_, mem, targets⟩ := passed_binding formed ret bound ref content type
    obtain ⟨u, own⟩ := siteCode_startArgsAreValues (R.code src) f.point f.act reach m.store store events
      entry _ dest next walk ran _ mem
    have own : h = .owned u := own
    rw [own] at targets
    cases targets
  | _ => cases passed

private theorem slots_apart {b : Place} {es : List Place} (slots : SlotsOf b es) (distinct : es.Nodup) :
    placesApart es = true := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.1 distinct
    have rest : SlotsOf b ps := fun q hq => slots q (List.mem_cons_of_mem _ hq)
    rw [placesApart, Bool.and_eq_true]
    refine ⟨List.all_eq_true.2 ?_, ih rest tail⟩
    intro q hq
    obtain ⟨i, rfl⟩ := slots p List.mem_cons_self
    obtain ⟨j, rfl⟩ := rest q hq
    rcases ov_slots_eq_or_apart b i j with eq | apart
    · exact (fresh (eq.symm ▸ hq)).elim
    · rw [Bool.not_eq_true']
      exact apart

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits} {env : Env}
  {start : EntryStart} {received : start.Formed}

private theorem typed_target (h : StaticPremises w permits src env start received)
    {s : Store} {rty : (R.setting src).Ty} {t : R.BodyTy} {q : Place}
    (own : R.ownType src rty = some t) (fit : holdsFitExcept (R.cells src) s t q [] = true) :
    (ownedAt s q).any (fun u => typedHeld (R.setting src) (.owned u) rty) = true := by
  obtain ⟨u, there, shape⟩ := ClauseReads.fits_value fit
  rw [Option.any_eq_true]
  refine ⟨u, by simp [ownedAt, there], StateProof.typedHeld_of_typed h.laws ?_⟩
  rw [h.typed rty t own u, shape]

theorem passed_capture (h : StaticPremises w permits src env start received)
    {s : Store} {rt : Root → Option R.BodyTy} {rty : (R.setting src).Ty} {t : R.BodyTy}
    {v : Held} {mode : Option RangeMode} (own : R.ownType src rty = some t)
    (ref : ReferenceAt (R.cells src) s rt t v)
    (kind : (v.base.isNone || ((R.cells src).rangeElem? t).isSome) = true)
    (matchesMode : v.base.isSome = mode.isSome)
    (keyed : ∀ b, v.base = some b → ((R.setting src).entryElement rty).isSome = b.keyed) :
    ∃ q, captureTyped (R.setting src) rty mode s q v = true := by
  cases v with
  | owned => exact False.elim ref
  | ref p ks =>
    have none : mode.isNone = true := by
      cases mode with
      | none => rfl
      | some => cases matchesMode
    refine ⟨p, ?_⟩
    simp only [captureTyped, Bool.and_eq_true]
    refine ⟨⟨none, beq_iff_eq.2 rfl⟩, ?_⟩
    exact typed_target h own (ref.fits kind)
  | range b es ks =>
    obtain ⟨whole, e, elem, targets⟩ := ref
    have found : (R.cells src).rangeElem? t = some e := by
      cases he : (R.cells src).rangeElem? t with
      | none => simp [Held.base, he] at kind
      | some _ => exact (rangeElem_eq he).symm.trans elem
    obtain ⟨el, element⟩ := Option.isSome_iff_exists.1 (h.types.ranges rty t e own found)
    obtain ⟨e', ownEl, elem'⟩ := h.types.elements rty el t own element
    obtain rfl : e = e' := Option.some.inj (elem.symm.trans elem')
    obtain ⟨slots, distinct⟩ := ov_range_ok whole
    refine ⟨b.toPlace, ?_⟩
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true]
    refine ⟨⟨⟨⟨matchesMode.symm, beq_iff_eq.2 rfl⟩, slots_apart slots distinct⟩, beq_iff_eq.2 (keyed b rfl)⟩,
      el, element, fun p hp => ?_⟩
    refine ⟨?_, (Option.any_eq_true _ _).1 (typed_target h ownEl (targets p hp).fits)⟩
    obtain ⟨k, rfl⟩ := slots p hp
    exact ov_covers_below _ _

/-- The row may have emptied a result destination after evaluating the
arguments. The call comparison keeps every selected place outside that
destination, including when an update passed its old value first. -/
theorem passed_contents {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowDone C P Ty)
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry args dests resume) {fa : Nat} {cb : Body Ty}
    (enter : d.R.nodeOf entry = some (fa, 0)) (body : d.R.prog[fa]? = some cb)
    {x : String} {t : Ty} {v : Held} (param : (x, t, BindMode.ref) ∈ cb.params)
    (passed : (x, v) ∈ args) {before : Store}
    (same : ∀ q : Place, (∀ dest ∈ dests, d.store.get? dest = none → dest.overlaps q = false) →
      before.get? q = d.store.get? q) :
    v.targets = some (heldPlaces v) ∧
    ReferenceAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) t v ∧
    (v.base.isNone || (d.R.tc.rangeElem? t).isSome) = true ∧
    selectorRootsLive d.R.lent d.store v = true ∧
    ∀ q ∈ heldPlaces v, before.get? q = d.store.get? q := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  rw [ctl] at ctrl
  obtain ⟨_, _, e, ws, _, _, at_, last, callee, _⟩ :=
    callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode ctrl
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans enter))
  obtain ⟨⟨_, bind⟩, call⟩ := d.checkedCall ctl last callee body
  obtain ⟨u, one, copy, ht⟩ := entry_pair bind.names bind.copies param
  have equal : u = v := Option.some.inj ((bind.lookup one).symm.trans (bind.lookup passed))
  subst u
  have targets : v.targets = some (heldPlaces v) := by
    cases v with
    | owned => cases ht
    | ref | range => rfl
  have values := d.callValues rowEventsAgreeShared rowBoundarySelected d.history.agree ctl enter body
  obtain ⟨ref, kind⟩ := values.reference x t param v passed
  refine ⟨targets, ref, kind, values.selectors x t param v passed, ?_⟩
  obtain ⟨k, hk⟩ := List.getElem?_of_mem param
  obtain ⟨_, _, j, _, offset, _⟩ := call.atParam bind hk
  rw [offset] at hk
  have filled := CallWrites.occupied_of ref targets
  intro q hq
  apply same q
  intro dest mem gone
  exact CallWrites.dest_apart d ctl last callee body bind.fresh hk copy targets filled mem gone q hq

end Kernel.DescribeProof
