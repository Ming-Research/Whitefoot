module

public import Whitefoot.DescribeProof.MeasureReturns
public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.ReferentVersions.ActivationRows
public import Whitefoot.TableOperands
public import Whitefoot.ViewsProof.Written

/-! # Matching a table operand with a caller's write (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.Extend StateProof.Growing

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a : ArrivalAt σ} {row : List RowEntry} {d : FormalReads} {h : Held}
  {p z : Place} {q : Path} {e : RowEntry}

/-- Locate the cut at the original element ordinal of a projected root. -/
theorem CutPath.of_member (mem : z ∈ heldRowPlaces e.path (some h)) :
    ∃ cut, CutPath e h cut z := by
  cases h with
  | owned => simp at mem
  | ref base keys =>
    rw [heldRowPlaces_ref, List.mem_singleton] at mem
    exact ⟨e.path.below, rfl, mem⟩
  | range base es keys =>
    rw [heldRowPlaces_range] at mem
    split at mem
    · rename_i empty
      obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp mem
      exact ⟨[i], List.isEmpty_iff.mp empty, i, rfl, atIndex⟩
    · cases mem

/-- Use the very same row entry for the symbolic and physical prefix. -/
theorem CutPath.common (mem : z ∈ heldRowPlaces e.path (some h))
    (covers : z.covers p = true) (apart : CallWrites.Apart h) (path : placeOf h q = some p) :
    ∃ cut tail, CutPath e h cut z ∧ q = cut ++ tail ∧ p = z.below tail := by
  obtain ⟨cut, atCut⟩ := CutPath.of_member mem
  obtain ⟨tail, eq⟩ := placeOf_order apart atCut.place path covers
  rw [← eq] at path
  exact ⟨cut, tail, atCut, eq.symm, Option.some.inj (path.symm.trans (placeOf_append atCut.place tail))⟩

/-- At argument evaluation the capture itself supplies the row places. -/
theorem BelowCut.of_member (entry : e ∈ row) (write : e.cat = .writes)
    (param : e.path.param = d.parameter) (mem : z ∈ heldRowPlaces e.path (some h))
    (covers : z.covers p = true) (apart : CallWrites.Apart h) (path : placeOf h q = some p) :
    BelowCut row d h p q := by
  obtain ⟨cut, tail, common⟩ := CutPath.common mem covers apart path
  exact ⟨e, entry, write, param, cut, z, tail, common⟩

/-- At return the saved entry gives the same membership. -/
theorem BelowCut.of_under {s : Store} {act : ActId}
    (entry : e ∈ row) (write : e.cat = .writes) (param : e.path.param = d.parameter)
    (saved : s.root? (.binding act (entryName d.parameter)) = some h)
    (under : UnderEntry s act e p) (apart : CallWrites.Apart h) (path : placeOf h q = some p) :
    BelowCut row d h p q := by
  obtain ⟨z, mem, covers⟩ := under
  rw [param, saved] at mem
  exact BelowCut.of_member entry write param mem covers apart path

/-- With an empty row path the original range ordinal comes directly
from the version path. Distinctness of the elements is unnecessary here. -/
theorem BelowCut.of_range {base : RunBase} {es keys : List Place}
    (entry : e ∈ row) (write : e.cat = .writes) (param : e.path.param = d.parameter)
    (empty : e.path.steps = []) (path : placeOf (.range base es keys) q = some p) :
    BelowCut row d (.range base es keys) p q := by
  cases q with
  | nil => cases path
  | cons i tail =>
    obtain ⟨z, selected, same⟩ := Option.map_eq_some_iff.mp path
    exact ⟨e, entry, write, param, [i], z, tail, ⟨empty, i, rfl, selected⟩, rfl, same.symm⟩

/-- Invert the operand list before losing the parameter position and lookup. -/
theorem table_operand {op : String} {t : TableTarget} (mem : t ∈ (tableCall st info op).targets) :
    ∃ i x ref, info.tableOperand st i x ref t.target ∧ st.rootVer t.target.root = some t.before ∧
      t.src = st.writeSource (st.locationsOf t.target) t.target.root (st.canon ref) := by
  obtain ⟨o, ho, ht⟩ := List.mem_flatMap.mp mem
  obtain ⟨x, hx, choice⟩ := List.mem_filterMap.mp ho
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp hx
  cases lookup : info.refs.lookup x with
  | none =>
    simp only [lookup] at choice
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp choice
    cases ht
  | some ref =>
    simp only [lookup, Option.some.injEq] at choice
    subst o
    obtain ⟨target, member, selected⟩ := List.mem_filterMap.mp ht
    obtain ⟨_, root, rfl⟩ := Option.map_eq_some_iff.mp selected
    exact ⟨i, x, ref, ⟨atIndex, lookup, member⟩, root, rfl⟩

/-- Selection supplies the actual reference value, even when the table
operation's set of changed slots is empty. -/
theorem table_hit {t : TableTarget} {ref : String}
    (src : t.src = st.writeSource (st.locationsOf t.target) t.target.root (st.canon ref))
    (hit : t.place v (evalAll σ v st) = some (p, q)) :
    t.target.selected v (evalAll σ v st) = true ∧
    (∃ keys, contentIn (evalAll σ v st) (st.canon (st.canon ref)) = some (.ref p keys)) ∧
    pathOf st v t.target.root (st.canon ref) p = some q := by
  unfold TableTarget.place at hit
  rw [src] at hit
  split at hit
  · rename_i selected
    split at hit
    · rename_i base keys value
      obtain ⟨_, path, pair⟩ := Option.map_eq_some_iff.mp hit
      cases pair
      exact ⟨selected, ⟨keys, value⟩, path⟩
    · cases hit
  · cases hit

/-- A successful lookup fixes the path in the original capture even when
the target was reached by slicing a previously selected range. -/
theorem table_capture {op : String} {t : TableTarget}
    (laws : StateLaws σ) (rooted : st.formalsRooted = true) (cover : CoversUnder σ st a v)
    (mem : t ∈ (tableCall st info op).targets) (formal : st.formal? t.src.root = some d)
    (held : a.capture d = some h) (hit : t.place v (evalAll σ v st) = some (p, q)) :
    CallWrites.Apart h ∧ placeOf h q = some p := by
  obtain ⟨_, _, ref, _, root, src⟩ := table_operand mem
  have same : a.sameBut a := ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨c, cap, saved⟩ := root_capture laws cover rooted same (mem_of_lookup _ root)
  rw [src] at formal
  have eq := Option.some.inj (held.symm.trans (saved d formal))
  subst c
  exact ⟨cap.apart, cap.path (st.canon ref) _ _ (table_hit src hit).2.2⟩

variable {T K : Type}

/-- The contributing node can differ from the entry node. Keep the
entire declared prefix, including positions, until the caller projects it. -/
theorem contribution_entry {prog : Prog T K} {self : Boundary T K} {b : BodyView T}
    {n : Nat} {path : CodePath} {x : String}
    (eff : eff2Check prog self b = none) (bound : n < b.nodes.length)
    (contributed : (⟨true, path⟩ : PathAccess) ∈ nodeContributes prog b n)
    (rooted : path.root = .refParam x) :
    ∃ w ∈ self.row, w.cat = .writes ∧ w.root = x ∧ w.steps <+: b.rowSteps n ⟨true, path⟩ := by
  obtain ⟨y, hy, same, cuts⟩ := ViewsProof.exhibited_cut (self := self) bound contributed rooted
  obtain ⟨w, hw, cat, len, place⟩ := ViewsProof.entry_states eff hy
  obtain ⟨_, cut⟩ := cuts w.steps.length len
  let access : PathAccess := ⟨true, path⟩
  have eq : (⟨.refParam w.root, w.steps⟩ : CodePath) =
      ⟨path.root, (b.rowSteps n access).take w.steps.length⟩ := place.symm.trans cut
  have root := congrArg CodePath.root eq
  have pre : w.steps <+: b.rowSteps n access := by
    rw [List.prefix_iff_eq_take]
    exact congrArg CodePath.steps eq
  exact ⟨w, hw, cat same, SRoot.refParam.inj (root.trans rooted), pre⟩

/-- EFF-2 projects the write of this operand even if no slot is selected.
A whole or part entry adds no field to the static steps of the argument. -/
theorem argument_entry {prog : Prog T K} {self callee : Boundary T K} {b : BodyView T}
    {n dests i : Nat} {site : CallSite} {paths : List CodePath} {path : CodePath}
    {e : Entry} {d : FormalReads} {t : RefTarget}
    (eff : eff2Check prog self b = none) (bound : n < b.nodes.length)
    (node : b.node n = .call site dests) (decl : boundaryOf prog site.callee = some callee)
    (arg : site.args[i]? = some (.ref paths)) (member : path ∈ paths) (aligned : path.tablePrefix d t)
    (entry : e ∈ callee.row) (write : e.cat = .writes)
    (pos : callee.params.findIdx? (·.name == e.root) = some i) (shape : staticSteps e.steps = []) :
    ∃ w ∈ self.row, w.cat = .writes ∧ w.root = d.parameter ∧ staticSteps w.steps <+: t.path.map SStep.code := by
  let substituted := { path with steps := path.steps ++ e.steps.map (substStep callee site.args) }
  have contributed : (⟨true, substituted⟩ : PathAccess) ∈ nodeContributes prog b n := by
    unfold nodeContributes
    rw [node]
    simp only [decl]
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨⟨i, ⟨true, substituted⟩, some e.steps⟩, ?_, rfl⟩
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨e, entry, ?_⟩
    simp only [pos, arg, write, beq_self_eq_true]
    exact List.mem_map.mpr ⟨path, member, rfl⟩
  obtain ⟨w, hw, cat, root, pre⟩ := contribution_entry eff bound contributed aligned.1
  have kept := ViewsProof.takeWhile_prefix RStep.isStatic pre
  change staticSteps w.steps <+: staticSteps (b.rowSteps n ⟨true, substituted⟩) at kept
  rw [ViewsProof.row_static] at kept
  change staticSteps w.steps <+: staticSteps (path.steps ++ e.steps.map (substStep callee site.args)) at kept
  rw [ViewsProof.static_append, shape, List.append_nil] at kept
  exact ⟨w, hw, cat, root, kept.trans aligned.2⟩

/-- Follow the parameter ordinal back to the caller's declaration. The
entry and call nodes can have different overlap states but must be in the
same function. This needs no run of the callee. -/
theorem listed_argument_entry {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {g : SourceFn} {pt : SPt} {st : State (R.setting src)} {info : CallInfo (R.setting src)}
    {op x ref : String} {i fn j n : Nat} {t : RefTarget} {d : FormalReads}
    (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : pt.fn = g.name)
    (node : w.nodeOf.node (entryOf g) = some (fn, j))
    {caller b o} (view : viewAt (R.functions src) (R.nodeStates src) w.views fn j = some (caller, b, n, o))
    (listed : (pt, some st, info) ∈ (R.symbolic src).calls (R.derives src))
    (table : (R.setting src).rowOp info.callee = some op)
    (operand : info.tableOperand st i x ref t) (formal : st.formal? t.root = some d)
    (ordinary : t.capture.isRun ≠ true) :
    ∃ e ∈ caller.boundary.row, e.cat = .writes ∧ e.root = d.parameter ∧
      staticSteps e.steps <+: t.path.map SStep.code := by
  letI := R.bodyTypes src
  obtain ⟨r, member, atWindow⟩ := (H.tableOperands pt st info listed op table i x ref t operand).resolve_left ordinary
  obtain ⟨_, _, other, _, _, _, _, _, _, _, _, e, _, _, here, bound, call, decl, arg,
    path, aligned, entry, writes, pos, shape⟩ :=
    H.tablePaths pt st info listed op table i x ref t operand d formal r member atWindow g hg name fn j node
  obtain ⟨hf, hb, _⟩ := ViewsProof.viewAt_some here
  have same : other = caller := Option.some.inj (hf.symm.trans (ViewsProof.viewAt_some view).1)
  subst other
  have eff := (ViewsProof.accepted_function H.accepts.calls (ViewsProof.fn_name hf).1 hb).2.2
  refine argument_entry eff bound call decl arg path aligned entry writes pos ?_
  rcases shape with empty | ⟨part, single, _⟩
  · rw [empty]; rfl
  · rw [single]; rfl

open DescribeProof

section Caller

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn}
  {body : Body R.BodyTy} {pt next : SPt} {before after : List (Act (R.setting src))}
  {initial : State (R.setting src)} {call : CallInfo (R.setting src)}

/-- The listed state is precisely the state after evaluating the arguments. -/
theorem continuation_listed
    (into : SymCode.into (R.symbolic src) next = .continuation pt before call after)
    (state : R.stateAt src pt = some initial) :
    (pt, some (initial.applyAll before), call) ∈ (R.symbolic src).calls (R.derives src) := by
  have found : (statesOf (R.symbolic src) (R.derives src)).lookup pt = some initial := state
  refine List.mem_filterMap.mpr ⟨_, HeaderCounters.into_mem into (by intro eq; cases eq), ?_⟩
  simp only [found, Option.map_some]

/-- Translate a write of the caller's boundary to the region the setting
lists for it. No symbolic transfer at the contributing node is required. -/
theorem region_of_boundary (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) {caller : Fn R.BodyTy R.Clause}
    (boundary : boundaryOf (R.functions src) g.name = some caller.boundary)
    {e : Entry} (mem : e ∈ caller.boundary.row) (write : e.cat = .writes) :
    ∃ region, (e.root, region) ∈ (R.setting src).rowWrites g.name ∧ writtenAs region e.steps = true := by
  letI := R.bodyTypes src
  obtain ⟨_, reading⟩ := H.callsRead
  obtain ⟨_, _, agree, _⟩ := stateCallsAgree H.reads reading hg boundary
  have listed : (e.root, e.steps) ∈ caller.boundary.entriesOf .writes :=
    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨mem, by simp [write]⟩, rfl⟩
  exact regionsWritten_right (Bool.and_eq_true_iff.mp agree.regions).2 listed

/-- The boundary at a node of the function's entry. -/
theorem boundary_region (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) {fn j n : Nat} {caller b o} {e : Entry}
    (node : w.nodeOf.node (entryOf g) = some (fn, j))
    (view : viewAt (R.functions src) (R.nodeStates src) w.views fn j = some (caller, b, n, o))
    (mem : e ∈ caller.boundary.row) (write : e.cat = .writes) :
    ∃ region, (e.root, region) ∈ (R.setting src).rowWrites g.name ∧ writtenAs region e.steps = true := by
  letI := R.bodyTypes src
  have key := (H.callees.functions (entryOf g) fn j node).source g hg (Formed.entry_point g).1
  have boundary : boundaryOf (R.functions src) g.name = some caller.boundary := by
    rw [key, boundaryOf, (ViewsProof.viewAt_some view).1]
    rfl
  exact region_of_boundary H hg boundary mem write

/-- Translate an exhibited caller write back to the formal's declared
region. This direction needs no selected element of the actual argument. -/
theorem region_of_entry (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : pt.fn = g.name)
    (into : SymCode.into (R.symbolic src) next = .continuation pt before call after)
    (state : R.stateAt src pt = some initial)
    {r : String} (formal : (initial.applyAll before).formal? r = some d)
    {caller : Fn R.BodyTy R.Clause}
    (boundary : boundaryOf (R.functions src) g.name = some caller.boundary)
    {e : Entry} (mem : e ∈ caller.boundary.row) (write : e.cat = .writes) (root : e.root = d.parameter) :
    ∃ region ∈ d.writes, writtenAs region e.steps = true := by
  letI := R.bodyTypes src
  obtain ⟨region, rowMem, written⟩ := region_of_boundary H hg boundary mem write
  obtain ⟨sig, atSig, fnName, _⟩ := H.reads.entry g hg
  have transfer := (CallWriteApart.call_formed H.accepts H.reads into state).2
  obtain ⟨wf, known⟩ := known_along_static H hg (pre := before) (post := []) (by simpa using transfer) name
  rw [KnownReferents.formal_known wf, known] at formal
  have here : knownOf R src g = (entryRoots (R.setting src) sig).known :=
    (KnownReferents.source_entry H.reads hg atSig).known
  rw [here] at formal
  obtain ⟨param, _, _, _, _, rfl⟩ := EntryArguments.known_param
    (EntryRows.entry_formed H.accepts H.reads hg atSig) (mem_of_lookup _ formal)
  refine ⟨region, ?_, written⟩
  change e.root = param at root
  rw [root, ← fnName] at rowMem
  exact List.mem_filterMap.mpr ⟨_, rowMem, by simp⟩

/-- Recover the write of the caller's formal from the declared effect,
keeping the path of that particular write among all writes of the root. -/
theorem FnRow.argument_region (row : FnRow R w src g body)
    (H : StaticPremises w permits src env start received) (hg : g ∈ (R.source src).fns)
    (name : pt.fn = g.name)
    (into : SymCode.into (R.symbolic src) next = .continuation pt before call after)
    (state : R.stateAt src pt = some initial)
    {op x ref : String} {i : Nat} {t : RefTarget}
    (table : (R.setting src).rowOp call.callee = some op)
    (operand : call.tableOperand (initial.applyAll before) i x ref t)
    (formal : (initial.applyAll before).formal? t.root = some d)
    (ordinary : t.capture.isRun ≠ true) :
    ∃ region ∈ d.writes, ∃ steps, writtenAs region steps = true ∧
      staticSteps steps <+: t.path.map SStep.code := by
  letI := R.bodyTypes src
  obtain ⟨fn, j, caller, b, n, o, node, _, view, _⟩ := row
  obtain ⟨e, mem, write, root, pre⟩ := listed_argument_entry H hg name node view
    (continuation_listed into state) table operand formal ordinary
  have key := (H.callees.functions (entryOf g) fn j node).source g hg (Formed.entry_point g).1
  have boundary : boundaryOf (R.functions src) g.name = some caller.boundary := by
    rw [key, boundaryOf, (ViewsProof.viewAt_some view).1]
    rfl
  obtain ⟨region, member, written⟩ :=
    region_of_entry H hg name into state formal (caller := caller) boundary mem write root
  exact ⟨region, member, e.steps, written, pre⟩

end Caller

end Kernel.ReferentVersions
