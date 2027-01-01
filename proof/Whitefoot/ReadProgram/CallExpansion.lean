module

public import Whitefoot.ReadProgram.CallOrigins

/-! # Offset targets at the event that supplied the call -/

@[expose] public section

namespace Kernel.ReadProgram

/-- A reference contributes the entire list of targets in the ownership
state at this event. A folded constant contributes no storage. -/
def StatementReader.Expansion (s : StatementReader) (use : CallUse)
    (p : Modules.PlaceW) (paths : List CodePath) : Prop :=
  (paths = [] ∧ (s.reader.r.folded s.i p.base).isSome) ∨
    ∃ key suffix, (scopeAt s.reader.r.fn s.pos).lookup p.base = some key ∧
      (paths = [⟨.binding key, suffix⟩] ∨
        ∃ base : ActualPlaces, use.env.targets use.state key = some base ∧ base.paths ≠ [] ∧
          (Kernel.resolve use.state ⟨.binding key, [.deref]⟩).mapM use.env.path = some base.paths ∧
          paths = base.paths.map fun q => { q with steps := q.steps ++ suffix })

theorem StatementReader.expand {s : StatementReader} {j prior : Nat} {use : CallUse}
    {p : Modules.PlaceW} {g : ActualPlaces}
    (used : s.useAt j prior = some use) (found : use.places.read p = some g) :
    s.reader.points.flow.atOccurrence j prior = some use.state ∧ s.Expansion use p g.paths := by
  unfold useAt at used
  dsimp only at used
  obtain ⟨state, folded | ⟨key, suffix, named, direct | held⟩⟩ := RecordBody.offset_origin used found
  · exact ⟨state, .inl folded⟩
  · exact ⟨state, .inr ⟨key, suffix, named, .inl direct⟩⟩
  · obtain ⟨base, target, nonempty, paths⟩ := held
    exact ⟨state, .inr ⟨key, suffix, named, .inr
      ⟨base, target, nonempty, (TargetReading.targets_paths target).1, paths⟩⟩⟩

/-- The two ordered concatenations retain argument numbers and the
positions of repeated reads within each argument. -/
def StatementReader.Offsets (s : StatementReader) (use : CallUse) (j prior : Nat)
    (callee : Boundary Ty RelClause) (c : Modules.CallW) (site : CallSite) : Prop :=
  ∃ inputs : List (String × Modules.AtomW),
    inputs.length = c.args.length ∧ c.args.length = callee.params.length ∧
    site.borrowOffsets = (Modules.indexed inputs).flatMap (fun (i,a) => (use.places.borrowPaths a).map (i, ·)) ∧
    ∀ (i : Nat) formal label a, callee.params[i]? = some formal → c.args[i]? = some (label,a) →
      ∃ actual : (String × Modules.AtomW), ∃ groups : List ActualPlaces, inputs[i]? = some actual ∧
        (∀ p, a = .borrow p → (formal.mode != .owned) = true) ∧
        groups.length = (writtenOffsets formal a).length ∧ (use.places.borrowPaths actual) = groups.flatMap (·.paths) ∧
        ∀ (k : Nat) p, (writtenOffsets formal a)[k]? = some p →
          ∃ g, groups[k]? = some g ∧ use.places.read p = some g ∧
            s.reader.points.flow.atOccurrence j prior = some use.state ∧ s.Expansion use p g.paths

theorem StatementReader.offsets {s : StatementReader} {j prior : Nat} {use : CallUse}
    {callee : Boundary Ty RelClause} {c : Modules.CallW} {site : CallSite}
    (used : s.useAt j prior = some use) (groups : CallGroups use.places callee c site) :
    s.Offsets use j prior callee c site := by
  obtain ⟨inputs, len, arity, flat, each⟩ := groups
  refine ⟨inputs, len, arity, flat, ?_⟩
  intro i formal label a hp ha
  obtain ⟨actual, atArg, mode, found⟩ := each i formal label a hp ha
  obtain ⟨gs, count, paths, atPos⟩ := PlaceScope.groups_positions found
  refine ⟨actual, gs, atArg, mode, count, paths, ?_⟩
  intro k p pos
  obtain ⟨g, atGroup, read⟩ := atPos k p pos
  exact ⟨g, atGroup, read, expand used read⟩

/-- Start from a node of the completed reading. In a result list the
event prefix counts boundary calls, while the expression prefix counts
all written calls, including operations that made no boundary node. -/
theorem production_offsets {b : Built} {o : Outer} {sites : List SourceSite} {calls : CallReading}
    {name : String} {body : FunctionReading} {j : Nat} {node : NodeView Ty} {site : CallSite}
    (read : readCallsChecked b o sites = .ok calls) (mem : (name, body) ∈ calls.readings)
    (hit : body.view.nodes[j]? = some node) (atSite : node.callSite? = some site) :
    ∃ s : StatementReader, ∃ pre : List (Nat × Nat), ∃ ph post cs c prior use callee,
      s.reader.f.name = name ∧ recordBody b s.reader.f = some s.reader.r ∧
      s.reader.points.flow.analysis = body.analysis ∧
      s.reader.r.statement s.pos = some (s.i, s.stmt) ∧
      stmtAt s.reader.f.body s.pos = some s.tree ∧
      s.reader.r.boundaryCalls s.i s.stmt = some cs ∧
      s.reader.subnodes s.pos = some (pre ++ (ph,j) :: post) ∧
      cs[(pre.filter s.consumes).length]? = some c ∧
      s.prior j = some (some prior) ∧ s.useAt j prior = some use ∧
      callTarget b o s.reader.r.caller.inst c = some site.callee ∧
      boundaryOf calls.functions site.callee = some callee ∧ s.Offsets use j prior callee c site ∧
      ∀ es, s.stmt.kind = .ret es → ∃ item k : Nat, es[item]? = some (.call c) ∧
        k = ((es.take item).flatMap itemCalls).length ∧ s.stmt.calls[k]? = some c := by
  obtain ⟨f, _, r, self, part, fn, pos, named, record, built, _, _, _, _, analysis, _,
    origin, installed⟩ := production_origin read mem hit atSite
  obtain ⟨s, cs, pre, ph, post, c, reader, position, stmt, tree, selected, nodes, atCall,
    prior, use, event, used, inserted⟩ := origin
  obtain ⟨callee, resolved, boundary, groups⟩ := RecordBody.callNode_groups (StatementReader.fresh_offsets used) inserted atSite
  refine ⟨s, pre, ph, post, cs, c, prior, use, callee, ?_, ?_, ?_, ?_, ?_, ?_, ?_, atCall,
    event, used, ?_, ?_, StatementReader.offsets used groups, ?_⟩
  · rw [reader]; exact named
  · rw [reader]; exact record
  · rw [reader]; exact analysis
  · rw [reader, position]; exact stmt
  · rw [reader, position]; exact tree
  · rw [reader]; exact selected
  · rw [reader, position]; exact nodes
  · rw [reader] at resolved
    change callTarget r.built o r.caller.inst c = some site.callee at resolved
    rw [built] at resolved
    rw [reader]; exact resolved
  · rw [reader] at boundary
    exact installed.trans boundary
  · intro es ret
    obtain ⟨item, k, _, here, count, written, _⟩ := RecordBody.return_origin selected atCall ret
    exact ⟨item, k, here, count, written⟩

end Kernel.ReadProgram
