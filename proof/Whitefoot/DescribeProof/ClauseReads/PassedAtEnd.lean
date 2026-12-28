import Whitefoot.DescribeProof.CalleeNames
import Whitefoot.DescribeProof.ClauseReads.Declared
import Whitefoot.DescribeProof.ClauseReads.PassedReferences
import Whitefoot.DescribeProof.ClauseReads.Return
import Whitefoot.ViewsProof.ReadApart

/-!
# A reference a return's clause reads through is valid (part L8)

A clause that a call's continuation adds reads through a reference parameter of
the callee only where the callee's contract reads through it, or an invariant
its referent carries does (`return_read_named`). EFF-5 compared that read, in
chapter 9's view of the call, with what the callee's row writes through the
other arguments, and chapter 7 gives from the comparison that the reference is
valid where the callee ended (`passed_to_end`).

`read_passed` joins the three, and gives the reference's targets the type
chapter 7 has for them. Its callee has one name in the three views: of what
chapter 7's event enters, of what chapter 9's node calls (`call_view`) and of
what the symbolic code declares (`continuation_declared`), by `CalleesNamed`.
That it is a function of the source follows from the row's own call and from
the callee having no supplied declaration (`CalleeNames.source_of_undeclared`).
-/

namespace Kernel

namespace ClauseReads

open DescribeProof DescribeProof.Formed

variable {R : Reader} {src : SourceProgram}

/-- The signature formed code enters a function by is formed. -/
theorem entry_formed (reads : R.Reads src)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src)) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) {sig : EntrySig (R.setting src)}
    (entry : (R.stateParams src).entry f = some sig) : sig.formed = true := by
  obtain ⟨settled, sig', entry', table, _⟩ := part_built R src reads f hf
  obtain rfl := Option.some.inj (entry.symm.trans entry')
  have mem : (({ fn := f.name, pos := [], tag := "entry" } : SPt), Into.entry sig) ∈ (R.symbolic src).table := by
    rw [symbolic_table]
    refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
    rw [table, buildFn_table _ _ _ f settled entry]
    simp
  have nodup := table_nodup R src reads
  have listed : ({ fn := f.name, pos := [], tag := "entry" } : SPt) ∈ SymCode.order (R.symbolic src) :=
    (topo_spec (R.symbolic src).table nodup).2.2.2 _ mem fun d hd => by simp [Into.deps] at hd
  have here := code.2 _ listed
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  have here := here.2
  rw [into_entry nodup mem] at here
  exact here

private theorem found_at {α : Type} {f : α → String} : ∀ {l : List α} {n : Nat} {a : α}, (l.map f).Nodup →
    l[n]? = some a → l.findIdx? (fun x => f x == f a) = some n
  | [], _, _, _, h => by simp at h
  | b :: l, 0, a, _, h => by
    obtain rfl : b = a := by simpa using h
    simp [List.findIdx?_cons]
  | b :: l, n + 1, a, nd, h => by
    have h : l[n]? = some a := by simpa using h
    rw [List.map_cons, List.nodup_cons] at nd
    have other : (f b == f a) = false := by
      refine beq_eq_false_iff_ne.2 fun eq => nd.1 ?_
      rw [eq]
      exact List.mem_map_of_mem (List.mem_of_getElem? h)
    rw [List.findIdx?_cons, other, found_at nd.2 h]
    rfl

variable {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}

/-- **The two views of a call a row makes**: the node of chapter 7 it is at, the
body its event enters and how the arguments are bound there, that body's
boundary in chapter 9, and that EFF-5 compared each reference parameter named
by a row entry or a contract read with what the call writes through the others
(`CallWrites.ReadApart`). -/
theorem call_sides (h : DescribePremises w permits src env start received) {made : Machine SourcePt} {s : StrandId}
    {strand : Strand SourcePt} {g : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store}
    {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    (owned : (w.realized src env start received).Reached made)
    (agreed : (w.realized src env start received).AgreedRun made)
    (running : RunningFrame (w.realized src env start received).code (w.realized src env start received).env made s
      strand g) (stack : strand.frames = g :: callers)
    (row : (w.realized src env start received).result made strand g =
      .ok store events (.call entry passed dests resume)) :
    letI := R.bodyTypes src
    ∃ fn j b node e fa ws cb boundary, w.nodeOf g.point = some (fn, j) ∧ (R.bodies src)[fn]? = some b ∧
      b.nodes[j]? = some node ∧ node.evs.getLast? = some e ∧ e.callee = some (fa, ws) ∧
      w.nodeOf entry = some (fa, 0) ∧ (R.bodies src)[fa]? = some cb ∧ (∃ a, EntryBindings cb store a passed) ∧
      boundaryOf (R.functions src) (w.views.name fa) = some boundary ∧ cb.params = boundary.bodyParams ∧
      ∀ n p, boundary.params[n]? = some p → p.mode ≠ .owned →
        ((∃ entry ∈ boundary.row, entry.root = p.name) ∨
          ∃ rd ∈ boundary.contractReads, rd.read.param = p.name) → ∃ i, n = i + callOffset e ∧
          ∀ a, (w.realized src env start received).stateAt fn j = some a →
            CallWrites.ReadApart (ctxAt (R.cells src) (R.answers src fn) b j)
              (stateBeforeLast (ctxAt (R.cells src) (R.answers src fn) b j) a node.evs) cb (CallAccess.callActuals e)
              (callOffset e) i := by
  letI := R.bodyTypes src
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of owned running row
  obtain ⟨_, fa, e, ws, _, _, enter, last, called, _⟩ := callEdge at'.atNode at'.control
  let d : RowDone (Started SiteCode) SourcePt R.BodyTy :=
    SharesKept.contextOf owned agreed running stack row at'
  obtain ⟨_, fa', cb, _, _, enter', body, _⟩ := rowCallArguments d rfl
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (enter.symm.trans enter'))
  obtain ⟨⟨act, bound⟩, call⟩ := d.checkedCall rfl last called body
  -- Chapter 9's call at the node.
  have va := h.ownership.views.agree
  have caller : (R.bodies src)[fn]? = some b := at'.body
  have callee : (R.bodies src)[fa]? = some cb := body
  have arg := ViewsProof.last_checked (st := a) (ViewsProof.clauses va.program).arguments caller at'.atNode
    (by
      have ins := Realized.ins_of_stateAt at'.body at'.state
      exact (congrArg (·.bind id) ins).trans rfl) last
  obtain ⟨f₉, v₉, n₉, o, site, boundary, view, makes, calls, named, params, distinct⟩ :=
    ViewsProof.call_view va caller at'.atNode (Ev.mem_of_getLast? last) arg called callee
  refine ⟨fn, j, b, node, e, fa, ws, cb, boundary, at'.point, caller, at'.atNode, last, called, enter, callee,
    ⟨act, bound⟩, by rw [← named]; exact calls, params, fun n p hn pmode used => ?_⟩
  have inBody : cb.params[n]? = some (p.name, p.type, .ref) := by
    rw [params]
    unfold Boundary.bodyParams
    rw [List.getElem?_map, hn]
    simp [pmode]
  obtain ⟨_, _, i, _, position, _⟩ := call.atParam bound inBody
  have position : n = i + callOffset e := position
  have found : boundary.params.findIdx? (·.name == p.name) = some (i + callOffset e) := by
    have here := found_at (f := fun x : BoundaryParam R.BodyTy => x.name) distinct hn
    rw [← position]
    exact here
  refine ⟨i, position, fun a' state' => ?_⟩
  obtain rfl : a = a' := Option.some.inj (at'.state.symm.trans state')
  obtain ⟨g₉, hg, eq⟩ := Option.map_eq_some_iff.1 calls
  exact ViewsProof.readApart_of_views va h.ownership.views.calls caller at'.atNode arg called callee view makes
    calls (by
      obtain ⟨_, _, _, o_eq⟩ := ViewsProof.viewAt_some view
      rw [o_eq]
      exact h.paths.appended _ _)
    (eq ▸ h.summaries g₉ (ViewsProof.fn_name hg).1)
    (fun _ _ actual => CallWrites.argument_located d rfl last called body actual) used found

/-- The comparison protects a parameter the row writes through even
when no clause reads it. In both cases the entry copy survives and the
selected values fit the parameter type at both ends of the call. At the call
the reference selects parts, or a word, of that type (`ReferenceAt`). What the
call enters is a function of the source (`source`). -/
theorem compared_passed (h : DescribePremises w permits src env start received)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (source : ∀ caller fa, w.nodeOf.node entry = some (fa, 0) →
      EntryOf (R.params src) (R.source src) caller entry info.callee →
        ∃ f ∈ (R.source src).fns, entry = entryOf f ∧ f.name = info.callee)
    (state : R.stateAt src (SPt.of g.point) = some st) {k : Frame SourcePt} {rs : List Owned}
    {atEnd : Machine SourcePt} (ends : CalleeEnds R src prior s g.act earlier k rs atEnd)
    {x : String} (used : (∃ r, (x, r) ∈ (R.setting src).rowWrites info.callee) ∨
      ∃ c tag, (c, tag) ∈ info.returnClauses ∧ ∃ u ∈ c.readUses, u.selection.isSome = true ∧ u.root = x)
    {ty : (R.setting src).Ty} (param : (x, ty) ∈ info.ctx.params)
    {rty : (R.setting src).Ty} (referent : (R.setting src).referent ty = some rty) {v : Held}
    (given : (x, v) ∈ passed) :
    refValid atEnd.trace (.binding k.act (entryName x)) = true ∧ v.counted ∧
      ∃ t ts, R.ownType src rty = some t ∧ v.targets = some ts ∧
        CallWrites.FitsAcross (R.cells src) store atEnd.store dests t v ts ∧
          ReferenceAt (R.cells src) store ((w.realized src env start received).rootTy strand.frames store) t v := by
  letI := R.bodyTypes src
  have refers : ((R.setting src).referent ty).isSome = true := by rw [referent]; rfl
  have plain : ∀ x ty k, (R.setting src).constant x = some (ty, k) → (R.setting src).referent ty = none :=
    fun x ty k h' => (h.reads.constants x ty k h').1
  have shape := returnShape_of (continuation_formed code into state)
  -- The node of the call, and the callee chapter 7 enters.
  have reach₀ := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  obtain ⟨owned₀, run₀⟩ := Others.owned_reached h free reach₀
  obtain ⟨live, st₀, found₀, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found₀)
  have running : RunningFrame (w.realized src env start received).code (w.realized src env start received).env made s
      strand g := ⟨reach₀, live, row.running, pending, mode, rest, stack⟩
  obtain ⟨fn, j, b, node, e, fa, ws, cb, boundary, at_, caller, atNode, last, called, enter, callee, ⟨_, bound⟩,
    of_name, params, compared⟩ := call_sides h owned₀ run₀ running stack row.row
  -- The function the symbolic code declares, and its boundary.
  have readyAt : g.point.caller = none := Others.ready_plain h free reach₀ row.ready
  obtain ⟨calledName, enters, _⟩ := EntryCalls.row_begins h.accepts h.reads readyAt state
    (EntryRows.source_begins (ph := 0) readyAt (by exact fun no => no) row.row)
  have viewed : w.views.name fa = calledName := CalleeNames.entry_name h.callees h.declarations enter enters
  obtain rfl : info.callee = calledName :=
    (h.callees.calls g.point fn j b node e fa ws at_ caller atNode last called q before info after into).trans viewed
  obtain ⟨f, hf, begins, named⟩ := source _ _ enter enters
  have name : f.name = w.views.name fa := named.trans viewed.symm
  have point : entry.fn = f.name := by rw [begins]; exact (Formed.entry_point f).1
  have callee_name : info.callee = f.name := named.symm
  obtain ⟨decl, declared, contract, ctx⟩ := continuation_declared h.reads into
  rw [callee_name] at declared
  obtain ⟨tyOf, reading⟩ := h.callsRead
  have of_f : boundaryOf (R.functions src) f.name = some boundary := by
    rw [name]
    exact of_name
  obtain ⟨sig, entered, _, agreed⟩ := stateCallsAgree h.reads reading hf of_f
  -- The type both views give the parameter's referent.
  obtain ⟨sig', entered', _, _, params', _⟩ := h.reads.declared f hf decl declared
  obtain rfl := Option.some.inj (entered.symm.trans entered')
  obtain ⟨rootTy, _, _, equations, decls⟩ := h.bindings f hf entry fa 0 cb point enter callee
  have rooted : rootTy x = some ty := by
    have mem := param
    rw [ctx, params'] at mem
    obtain ⟨⟨x, t, r⟩, listed, eq⟩ := List.mem_map.1 mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact equations.parameter entered listed
  have agree := agreed decl declared (entry_formed h.reads code hf entered)
  have inSig : (x, ty, ((R.setting src).referent ty).isSome) ∈ (decl.sig f.name).params := by
    rw [ctx] at param
    exact List.mem_map.2 ⟨_, param, rfl⟩
  obtain ⟨p, hp, pname⟩ : ∃ p ∈ boundary.params, p.name = x := by
    have mem : x ∈ boundary.params.map (·.name) := by
      rw [← agree.params]
      exact List.mem_map.2 ⟨_, inSig, rfl⟩
    exact List.mem_map.1 mem
  have pmode : p.mode ≠ .owned := by
    have mode : ((R.setting src).referent ty).isSome = (p.mode != .owned) := agree.modes _ inSig p hp pname.symm
    rw [refers] at mode
    exact bne_iff_ne.1 mode.symm
  have named : (∃ e ∈ boundary.row, e.root = p.name) ∨
      ∃ rd ∈ boundary.contractReads, rd.read.param = p.name := by
    rcases used with ⟨r, mem⟩ | ⟨c, tag, hs, u, hu, selects, rfl⟩
    · rw [callee_name] at mem
      have listed : (x, r.rowTokens) ∈ ((R.setting src).rowWrites f.name).map fun w => (w.1, w.2.rowTokens) :=
        List.mem_map.mpr ⟨_, mem, rfl⟩
      rw [agree.writes] at listed
      obtain ⟨e, he, eq⟩ := List.mem_map.mp listed
      unfold Boundary.rowEntries at he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      have root : a.root = x := congrArg Prod.fst eq
      exact .inl ⟨a, (List.mem_filter.mp ha).1, root.trans pname.symm⟩
    · obtain ⟨rd, hrd, at_root⟩ :=
        return_read_named h.laws plain shape agree contract ctx hs hu selects hp pmode pname
      exact .inr ⟨rd, hrd, at_root.trans pname.symm⟩
  -- The parameter's position, and the reference bound there.
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hp
  have inBody : cb.params[n]? = some (x, p.type, .ref) := by
    rw [params]
    unfold Boundary.bodyParams
    rw [List.getElem?_map, hn]
    simp [pname, pmode]
  obtain ⟨i, position, read⟩ := compared n p hn pmode named
  obtain ⟨v', one, two, refers'⟩ := entry_pair bound.names bound.copies (List.mem_of_getElem? inBody)
  obtain rfl : v = v' := Option.some.inj ((bound.lookup given).symm.trans (bound.lookup one))
  obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.1 refers'
  subst position
  have done := passed_to_end h free ex direct row ends at_ caller atNode last called callee inBody two targets read
  have own : ((R.setting src).referent ty).bind (R.ownType src) = some p.type :=
    decls x ty p.type .ref rooted (StructuralRow.param_decl bound.distinct (List.mem_of_getElem? inBody))
  rw [referent] at own
  exact ⟨done.2.1, done.2.2.1, p.type, ts, own, targets, done.2.2.2⟩

/-- **A reference parameter that a return's clause reads through holds what the
call passed, and is valid where the callee ended.** What it selects is of the
type chapter 7 gives the referent's type, there and where the calling row
ended. The callee has no supplied declaration; what a library function's
return reads is `SuppliedReturnsReadThere`. -/
theorem read_passed (h : DescribePremises w permits src env start received)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (undeclared : R.declaration src info.callee = none)
    (state : R.stateAt src (SPt.of g.point) = some st) {k : Frame SourcePt} {rs : List Owned}
    {atEnd : Machine SourcePt} (ends : CalleeEnds R src prior s g.act earlier k rs atEnd) {c : Stated}
    {tag : Option String} (hs : (c, tag) ∈ info.returnClauses) {u : ReadUse} (hu : u ∈ c.readUses)
    (selects : u.selection.isSome = true) {ty : (R.setting src).Ty} (param : (u.root, ty) ∈ info.ctx.params)
    {rty : (R.setting src).Ty} (referent : (R.setting src).referent ty = some rty) {v : Held}
    (given : (u.root, v) ∈ passed) :
    refValid atEnd.trace (.binding k.act (entryName u.root)) = true ∧ v.counted ∧
      ∃ t ts, R.ownType src rty = some t ∧ v.targets = some ts ∧
        CallWrites.FitsAcross (R.cells src) store atEnd.store dests t v ts := by
  obtain ⟨valid, counted, t, ts, own, targets, fits, _⟩ :=
    compared_passed h code free ex direct row into
      (fun _ _ _ => CalleeNames.source_of_undeclared h.declarations undeclared) state ends (.inr ⟨c, tag, hs, u, hu, selects, rfl⟩)
      param referent given
  exact ⟨valid, counted, t, ts, own, targets, fits⟩

end ClauseReads
end Kernel
