module

public import Whitefoot.StateProof.Entry
public import Whitefoot.DescribeProof.EntryArrivals
public import Whitefoot.DescribeProof.PassedCapture
public import Whitefoot.DescribeProof.TakenFrom
public import Whitefoot.ViewsProof.ReadApart

/-!
# The signature at a completed entering row (part L8)

The caller already identifies the entry node. In the present linkage that
node has a site, so a supplied point cannot be entered. This argument needs
neither a step to a new frame nor the invariant of such a frame.
-/

@[expose] public section


namespace Kernel.DescribeProof.EntryRows

open _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}

private theorem contract_params {σ : StateSetting} {sig : EntrySig σ} (formed : sig.formed = true) :
    sig.params.map Prod.fst = sig.contract.params := by
  simp only [EntrySig.formed, Bool.and_eq_true] at formed
  exact beq_iff_eq.1 formed.1.1.1.1.1.2

/-- The same parameter names in the ownership body, boundary and contract. -/
theorem body_names (h : StaticPremises w permits src env start received)
    {i : Nat} {b : Body R.BodyTy} (body : (R.bodies src)[i]? = some b)
    {g : SourceFn} (mem : g ∈ (R.source src).fns) (name : g.name = w.views.name i)
    {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig)
    {info : CallInfo (R.setting src)} (entered : EntryFrame.Entered sig info) :
    b.params.map Prod.fst = info.contract.params := by
  letI := R.bodyTypes src
  obtain ⟨boundary, of_name, params, _⟩ := ViewsProof.body_view h.ownership.views.agree body
  have atName : boundaryOf (R.functions src) g.name = some boundary := by rw [name]; exact of_name
  obtain ⟨_, reading⟩ := h.callsRead
  obtain ⟨_, same, agree, _⟩ := stateCallsAgree h.reads reading mem atName
  cases Option.some.inj (same.symm.trans entry)
  rw [params, entered.named, ← contract_params entered.formed, agree.params]
  rw [Boundary.bodyParams, List.map_map]
  rfl

theorem passed_entry {m : Machine SourcePt} (h : RunsAt w permits src env start received m)
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    (ready : Ready m s f) (found : m.strand? s = some strand)
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (state : R.stateAt src (SPt.of f.point) = some st)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).owedCalls)
    {store : Store} {events : List RowEvent} {c : Control SourcePt} {pt : SourcePt} {args : List (String × Held)}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (enters : Entering c pt args) :
    (∀ a ∈ args, ∃ x ∈ info.contract.params, a.1 = x ∨ a.1 = entryName x) ∧
    CallEdges.Given (R.stateParams src) before info ∧
    ∃ i g sig, w.nodeOf pt = some (i, 0) ∧ g ∈ (R.source src).fns ∧ pt = entryOf g ∧
      g.name = info.callee ∧ g.name = w.views.name i ∧ (R.stateParams src).entry g = some sig ∧
      EntryFrame.Entered sig info ∧ ∀ other, R.SignatureOf src pt info.callee other ↔ other = sig := by
  have plain := Others.ready_plain h ready
  obtain ⟨pt', enters', at_, given, _⟩ := owed_row h.accepts h.reads plain state listed ran enters.passes
  have eq := enters'.unique enters
  subst pt'
  have readyRow := ready
  obtain ⟨-, _, there, -, -, -, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (there.symm.trans found)
  have row : RanRow (R.started src start received) m s _ f callers store events c :=
    ⟨readyRow, there, frames, ran⟩
  obtain ⟨_, _, _, real⟩ := row.realized h
  obtain ⟨i, node, names⟩ := entering_names enters real
  have source : ∀ fn, (R.layout src).supplied pt ≠ some fn := by
    intro fn supplied
    have none := h.base.supplied.1 pt (by simp [supplied])
    cases none.symm.trans (h.runs.site pt i 0 node)
  obtain ⟨g, mem, point, name⟩ : ∃ g ∈ (R.source src).fns, pt = entryOf g ∧ g.name = info.callee := by
    rcases at_ with own | ⟨offset, t, target, kind, _⟩
    · exact own
    · obtain ⟨_, _, _, _, _, _, agree⟩ := h.declarations _ offset t target
      exact (source t.name (agree.entered pt kind).2.1).elim
  have key : g.name = w.views.name i :=
    (h.callees.functions pt i 0 node).source g mem ((congrArg SourcePt.fn point).trans (Formed.entry_point g).1)
  obtain ⟨sig, lookup, _⟩ := h.reads.entry g mem
  have entered := entered_signature h.accepts h.reads mem lookup given name.symm
  refine ⟨?_, given, i, g, sig, node, mem, point, name, key, lookup, entered, ?_⟩
  · cases body : (R.bodies src)[i]? with
    | none =>
      rw [body] at names
      have empty : args = [] := List.map_eq_nil_iff.mp names
      simp [empty]
    | some b =>
      rw [body] at names
      exact passed_names names (body_names h.static body mem key lookup entered)
  · intro other
    constructor
    · rintro (⟨g', mem', _, name', lookup'⟩ | ⟨_, _, _, marker, _⟩)
      · have same := Formed.function_same h.reads mem' mem (name'.trans name.symm)
        subst g'
        exact Option.some.inj (lookup'.symm.trans lookup)
      · exact (source _ marker).elim
    · rintro rfl
      exact .inl ⟨g, mem, point, name, lookup⟩

private theorem lookup_range (x : String) (xs : List (String × RangeMode)) :
    (xs.lookup x).isSome = xs.any (·.1 == x) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rcases y with ⟨name, mode⟩
    by_cases eq : name = x
    · subst name
      simp [List.lookup]
    · simp [List.lookup, beq_eq_false_iff_ne.mpr eq, beq_eq_false_iff_ne.mpr (Ne.symm eq), ih]

/-- A written range must have an element type, independently of what
the calling row passed. -/
private theorem written_element {σ : StateSetting} {sig : EntrySig σ}
    (formed : sig.formed = true) {x : String} {ty rty : σ.Ty}
    (param : (x, ty, true) ∈ sig.params) (refers : σ.referent ty = some rty)
    (range : (sig.ranges.lookup x).isSome = true) : (σ.element rty).isSome = true := by
  obtain ⟨m, lookup⟩ := Option.isSome_iff_exists.1 range
  have distinct := (StateProof.params_apart formed).1
  simp only [EntrySig.formed, Bool.and_eq_true] at formed
  have found := List.all_eq_true.1 formed.2 (x, m) (StateProof.mem_of_lookup _ lookup)
  obtain ⟨⟨y, t, flag⟩, mem, valid⟩ := List.any_eq_true.1 found
  simp only [Bool.and_eq_true, beq_iff_eq] at valid
  have eq := StateProof.eq_of_name (·.1) (List.pairwise_map.2 distinct)
    (List.mem_filter.1 mem).1 param valid.1
  cases eq
  simpa [refers] using valid.2

/-- The range bit in the state and in the chapter 9 parameter comes from
the same declaration. A reference to selected entries has it in the state alone. Chapter 7 records the referent type in either case. -/
theorem passed_parameter (h : StaticPremises w permits src env start received)
    {i : Nat} {b : Body R.BodyTy} (body : (R.bodies src)[i]? = some b)
    (distinct : b.boundNames.Nodup)
    {g : SourceFn} (mem : g ∈ (R.source src).fns) (name : g.name = w.views.name i)
    (node : w.nodeOf (entryOf g) = some (i, 0))
    {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig)
    {info : CallInfo (R.setting src)} (entered : EntryFrame.Entered sig info)
    {x : String} {ty rty : (R.setting src).Ty} (param : (x, ty) ∈ info.ctx.params)
    (refers : (R.setting src).referent ty = some rty) :
    ∃ boundary p, boundaryOf (R.functions src) g.name = some boundary ∧ p ∈ boundary.params ∧
      p.name = x ∧ (x, p.type, BindMode.ref) ∈ b.params ∧ R.ownType src rty = some p.type ∧
      (sig.ranges.lookup x).isSome =
        (p.mode == .rangeRef || p.mode == .ref && ((R.setting src).entryElement rty).isSome) ∧
      ((sig.ranges.lookup x).isSome = true → ((R.setting src).element rty).isSome = true) ∧
      parameterRunMatches ((R.setting src).element rty).isSome ((R.setting src).entryElement rty).isSome
        (sig.ranges.lookup x) (w.types.runs i x) = true := by
  letI := R.bodyTypes src
  obtain ⟨boundary, of_name, params, _⟩ := ViewsProof.body_view h.ownership.views.agree body
  have of_g : boundaryOf (R.functions src) g.name = some boundary := by rw [name]; exact of_name
  obtain ⟨tyOf, reading⟩ := h.callsRead
  obtain ⟨_, same, agree, _⟩ := stateCallsAgree h.reads reading mem of_g
  cases Option.some.inj (same.symm.trans entry)
  rw [← entered.params] at param
  obtain ⟨⟨y, u, isRef⟩, inSig, eq⟩ := List.mem_map.1 param
  have xy : y = x := (Prod.mk.inj eq).1
  have ut : u = ty := (Prod.mk.inj eq).2
  subst x ty
  have flag : isRef = true := by
    have hr : ((R.setting src).referent u).isSome = isRef := EntrySig.formed_refs entered.formed _ inSig
    rw [refers] at hr
    exact hr.symm
  subst isRef
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 inSig
  have named := congrArg (fun ns : List String => ns[k]?) agree.params
  simp only [List.getElem?_map, hk, Option.map_some] at named
  obtain ⟨p, atP, pname⟩ := Option.map_eq_some_iff.1 named.symm
  have hp := List.mem_of_getElem? atP
  have mode : ((R.setting src).referent u).isSome = (p.mode != .owned) :=
    (EntrySig.formed_refs entered.formed _ inSig).trans (agree.modes _ inSig p hp pname.symm)
  rw [refers] at mode
  have pmode : p.mode ≠ .owned := bne_iff_ne.1 mode.symm
  have inBody : (y, p.type, BindMode.ref) ∈ b.params := by
    rw [params, Boundary.bodyParams]
    exact List.mem_map.2 ⟨p, hp, by simp [pname, pmode]⟩
  obtain ⟨_, _, _, equations, decls⟩ := h.bindings g mem (entryOf g) i 0 b (Formed.entry_point g).1 node body
  have own : ((R.setting src).referent u).bind (R.ownType src) = some p.type :=
    decls y u p.type .ref (equations.parameter entry inSig) (StructuralRow.param_decl distinct inBody)
  rw [refers] at own
  have slot : b.params[k]? = some (y, p.type, BindMode.ref) := by
    rw [params, Boundary.bodyParams, List.getElem?_map, atP]
    simp [pname, pmode]
  have table := h.rows.parameterRuns g mem i b _ node name body entry k y p.type u rty slot hk refers
  refine ⟨boundary, p, of_g, hp, pname, inBody, own, ?_, written_element entered.formed inSig refers, table⟩
  obtain ⟨d, hd, prod, decl⟩ := h.reads.functions g mem
  subst g
  have written := (reading.boundary d hd prod _ entry boundary of_g).modes p hp
  have type : (R.setting src).referent u = some (tyOf p.type) := agree.types _ inSig p hp pname.symm
  rw [lookup_range, h.reads.rows.ranges d hd prod _ entry, ← pname, Option.some.inj (refers.symm.trans type)]
  exact written.2.symm

end Kernel.DescribeProof.EntryRows
