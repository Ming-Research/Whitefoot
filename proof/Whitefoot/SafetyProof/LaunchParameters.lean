module

public import Whitefoot.SafetyProof.LaunchRecord
public import Whitefoot.SafetyProof.LaunchActions
public import Whitefoot.ConcurrencyProof.ReplaySteps

@[expose] public section


namespace Kernel.MemberEntry
open Creation DescribeProof

/-- At entry, object creations and shares precede the argument records. -/
def entryPrefix (start : EntryStart) : History :=
  appendEvents #[] [] [] (start.objects.zipIdx.flatMap fun x =>
    .create ([], x.2) :: List.replicate (x.1.handles - 1) (.share ([], x.2)))

/-- The ordinal counts only reference arguments before this argument.
Keep the precise prefix and suffix around the emission. -/
def AtArgument (m : Machine SourcePt) (t : History) (s o : StrandId) (act : ActId)
    (prior : List (String × Held)) (x : String) (v : Held) (rest : List (String × Held))
    (ts : List Place) : Prop :=
  let pre := appendEvents t s o (bindEvents act prior)
  m.store.root? (.binding act x) = some v ∧
    lastBind m.trace (.binding act x) = some (pre.size, ts, v.support) ∧
    m.trace = appendEvents (pre.push ⟨s, .refBind (.binding act x) ts v.support, o, false⟩)
      s o (bindEvents act rest)

private theorem argument {m : Machine SourcePt} (t : History) (s o : StrandId) (act : ActId)
    (prior : List (String × Held)) (x : String) (v : Held) (rest : List (String × Held))
    (ts : List Place) (targets : v.targets = some ts) (last : x ∉ rest.map Prod.fst)
    (stored : m.store.root? (.binding act x) = some v)
    (trace : m.trace = appendEvents t s o (bindEvents act (prior ++ (x,v)::rest))) :
    AtArgument m t s o act prior x v rest ts := by
  refine ⟨stored, ?_, ?_⟩
  · rw [trace]
    exact finalBindingAt t s o act prior x v rest ts targets last
  · have splitArgs : bindEvents act (prior ++ (x,v)::rest) =
        bindEvents act prior ++ .refBind (.binding act x) ts v.support :: bindEvents act rest := by
      simp [bindEvents, targets]
    rw [trace, splitArgs, append_more, append_cons]

theorem entryArgument (code : Started SiteCode)
    (prior : List (String × Held)) (x : String) (v : Held) (rest : List (String × Held))
    (ts : List Place) (args : code.start.args = prior ++ (x,v)::rest)
    (targets : v.targets = some ts) (last : x ∉ rest.map Prod.fst) :
    AtArgument (Machine.start code) (entryPrefix code.start) [] [] code.start.act prior x v rest ts := by
  apply argument _ _ _ _ _ _ _ _ _ targets last
  · have mem : (x,v) ∈ code.start.args := by rw [args]; simp
    exact Machine.start_arg (c := code) (P := SourcePt) mem
  · rw [← args]
    unfold entryPrefix
    rw [← append_more]
    change ((startEvents code.start).map fun k => (⟨[], k, [], false⟩ : Event)).toArray =
      appendEvents #[] [] [] (startEvents code.start)
    simp [appendEvents]

variable {code : Started SiteCode} {env : Env} {m n : Machine SourcePt}
  {s : StrandId} {st : Strand SourcePt} {fr : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {events : List RowEvent} {entry resume : SourcePt} {dests : List Place}
  {args : List (String × Held)}

private theorem transferArgument {ctl : Control SourcePt} (step : stepBy code env m s = some n)
    (row : RanRow code m s st fr fs store events ctl)
    (kind : (∃ pt ds next, ctl = .call pt args ds next) ∨ (∃ pt rel, ctl = .tail pt args rel))
    (on : m.record = true) (prior : List (String × Held)) (x : String) (v : Held)
    (rest : List (String × Held)) (ts : List Place) (splitArgs : args = prior ++ (x,v)::rest)
    (targets : v.targets = some ts) (last : x ∉ rest.map Prod.fst) :
    let u := m.afterRow st.id store events
    AtArgument n u.trace st.id (u.originOf st.id) (fr.origin, (m.counts fr.origin).acts)
      prior x v rest ts := by
  obtain ⟨m₂, e, raw⟩ := stepBy_next step
  rw [ReplaySteps.commitOf step raw]
  obtain ⟨hend, ⟨z, look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (row.found.symm.trans look)
  obtain ⟨_, _, found, _, owes, mode, _⟩ := row.ready
  obtain rfl := Option.some.inj (row.found.symm.trans found)
  rw [stepStrand_row hend look active room owes mode] at raw
  unfold rowStep at raw
  have same : ({ st with steps := st.steps + 1 } : Strand SourcePt).reach = st.reach := rfl
  rw [same] at raw
  simp only [row.frames, row.ran] at raw
  have plain : ctl.endsWindow = false := by
    rcases kind with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  rw [rowStamp_plain _ _ _ _ _ _ plain, WindowStamp.kinds_none, windowStrand_plain _ _ _ plain] at raw
  let u := m.afterRow st.id store events
  obtain ⟨accs, eff, control⟩ : ∃ (accs : List Access) (eff : List Effect),
      applyControl env u { st with steps := st.steps + 1, frames := fr :: fs } fr fs
        ctl accs eff = .next m₂ e := ⟨_, _, raw⟩
  have count : u.counts fr.origin = m.counts fr.origin := Machine.afterRow_counts _ _ _ _ _
  have recOn : u.record = true := (Machine.afterRow_record _ _ _ _).trans on
  let act := (fr.origin, (u.counts fr.origin).acts)
  let updated : Machine SourcePt := { u with store := bindArgs u.store act args }
  let emitted := updated.emit st.id (bindEvents act args)
  have output : (commit m₂ e).store = emitted.store ∧ (commit m₂ e).trace = emitted.trace := by
    rcases kind with ⟨pt, ds, next, rfl⟩ | ⟨pt, rel, rfl⟩
    · simp only [applyControl] at control
      cases control
      exact ⟨rfl, rfl⟩
    · simp only [applyControl] at control
      split at control
      · contradiction
      split at control
      · contradiction
      cases control
      exact ⟨rfl, rfl⟩
  apply argument _ _ _ _ _ _ _ _ _ targets last
  · rw [output.1]
    change (updated.emit st.id (bindEvents act args)).store.root? _ = _
    rw [Machine.emit, ite_eq_left (show updated.record = true from recOn), ← count]
    change (bindArgs u.store act args).root? (.binding act x) = _
    rw [splitArgs]
    exact lastArgument _ _ _ _ _ _ last
  · rw [output.2]
    change (updated.emit st.id (bindEvents act args)).trace = _
    rw [Machine.emit, ite_eq_left (show updated.record = true from recOn), ← count, ← splitArgs]
    rfl

theorem callArgument (step : stepBy code env m s = some n)
    (row : RanRow code m s st fr fs store events (.call entry args dests resume))
    (on : m.record = true) (prior : List (String × Held)) (x : String) (v : Held)
    (rest : List (String × Held)) (ts : List Place) (splitArgs : args = prior ++ (x,v)::rest)
    (targets : v.targets = some ts) (last : x ∉ rest.map Prod.fst) :
    let u := m.afterRow st.id store events
    AtArgument n u.trace st.id (u.originOf st.id) (fr.origin, (m.counts fr.origin).acts)
      prior x v rest ts := by
  exact transferArgument step row (.inl ⟨entry,dests,resume,rfl⟩) on prior x v rest ts splitArgs targets last

theorem tailArgument {rel : List (Place × (Owned → List ObjId))} (step : stepBy code env m s = some n)
    (row : RanRow code m s st fr fs store events (.tail entry args rel))
    (on : m.record = true) (prior : List (String × Held)) (x : String) (v : Held)
    (rest : List (String × Held)) (ts : List Place) (splitArgs : args = prior ++ (x,v)::rest)
    (targets : v.targets = some ts) (last : x ∉ rest.map Prod.fst) :
    let u := m.afterRow st.id store events
    AtArgument n u.trace st.id (u.originOf st.id) (fr.origin, (m.counts fr.origin).acts)
      prior x v rest ts := by
  exact transferArgument step row (.inr ⟨entry,rel,rfl⟩) on prior x v rest ts splitArgs targets last

/-- Program entry, ordinary calls and self-tail transfers bind parameters.
An overlap launch can only copy an existing reference. -/
inductive ParameterSite (code : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) :
    Nat → SourcePt → ActId → List (String × Held) → History → StrandId → StrandId → Prop where
  | entry (start : ms 0 = Machine.start code) :
      ParameterSite code env ms 0 (Code.entry code) code.start.act code.start.args
        (entryPrefix code.start) [] []
  | call {j s st fr fs store events entry args dests resume}
      (step : stepBy code env (ms j) s = some (ms (j+1)))
      (row : RanRow code (ms j) s st fr fs store events (.call entry args dests resume))
      (on : (ms j).record = true) :
      ParameterSite code env ms (j+1) entry (fr.origin, ((ms j).counts fr.origin).acts) args
        ((ms j).afterRow st.id store events).trace st.id
        (((ms j).afterRow st.id store events).originOf st.id)
  | tail {j s st fr fs store events entry args rel}
      (step : stepBy code env (ms j) s = some (ms (j+1)))
      (row : RanRow code (ms j) s st fr fs store events (.tail entry args rel))
      (on : (ms j).record = true) :
      ParameterSite code env ms (j+1) entry (fr.origin, ((ms j).counts fr.origin).acts) args
        ((ms j).afterRow st.id store events).trace st.id
        (((ms j).afterRow st.id store events).originOf st.id)

theorem ParameterSite.argument {ms : Nat → Machine SourcePt} {j : Nat} {act : ActId}
    {t : History} {o : StrandId} {prior rest : List (String × Held)} {x : String}
    {v : Held} {ts : List Place}
    (site : ParameterSite code env ms j entry act args t s o)
    (atName : args = prior ++ (x,v)::rest) (targets : v.targets = some ts)
    (last : x ∉ rest.map Prod.fst) : AtArgument (ms j) t s o act prior x v rest ts := by
  cases site with
  | entry start =>
    rw [start]
    exact entryArgument code prior x v rest ts atName targets last
  | call step row on => exact callArgument step row on prior x v rest ts atName targets last
  | tail step row on => exact tailArgument step row on prior x v rest ts atName targets last

/-- The predecessor identifies the declaration and entry holder. The
machine binding and its position follow from the argument list. -/
def Parameter {R : Reader} (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (bound : Nat) (root : Root) (v : Held)
    (ts : List Place) (i : Nat) (h : Holder R.BodyTy) (a : AState R.BodyTy) : Prop :=
  ∃ j entry act args t s o prior rest, j ≤ bound ∧
    ParameterSite code env ms j entry act args t s o ∧
    args = prior ++ (h.name,v)::rest ∧ h.name ∉ rest.map Prod.fst ∧
    root = .binding act h.name ∧ v.targets = some ts ∧
    i = (appendEvents t s o (bindEvents act prior)).size ∧
    ∃ f body ty, w.nodeOf entry = some (f,0) ∧ (R.bodies src)[f]? = some body ∧
      (h.name,ty,.ref) ∈ body.params ∧ a = entryState body ∧
      a.holders.find? (·.name == h.name) = some h

theorem Parameter.received {R : Reader} {w : Witness R} {src : SourceProgram}
    {ms : Nat → Machine SourcePt} {bound i : Nat} {root : Root} {v : Held}
    {ts : List Place} {h : Holder R.BodyTy} {a : AState R.BodyTy}
    (source : Parameter w src code env ms bound root v ts i h a) :
    ∃ j entry act args t s o prior rest, j ≤ bound ∧
      ParameterSite code env ms j entry act args t s o ∧
      args = prior ++ (h.name,v)::rest ∧ root = .binding act h.name ∧
      (ms j).store.root? root = some v ∧ lastBind (ms j).trace root = some (i,ts,v.support) ∧
      AtArgument (ms j) t s o act prior h.name v rest ts := by
  obtain ⟨j,entry,act,args,t,s,o,prior,rest,le,site,atName,last,rfl,targets,rfl,_⟩ := source
  have actual := site.argument atName targets last
  exact ⟨j,entry,act,args,t,s,o,prior,rest,le,site,atName,rfl,actual.1,actual.2.1,actual⟩

/-- What made a binding: a source event of a row, the begin of an atomic
statement, or the passing of an argument. -/
def BindingSource {R : Reader} (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (bound : Nat) (root : Root) (v : Held)
    (ts : List Place) (i : Nat) (h : Holder R.BodyTy) (a : AState R.BodyTy) : Prop :=
  Formation w src code env ms bound root v ts i h a ∨
  Opening w src code env ms bound root v ts i h a ∨
  Parameter w src code env ms bound root v ts i h a

#print axioms ParameterSite.argument
#print axioms Parameter.received
#print axioms entryArgument
#print axioms callArgument
#print axioms tailArgument

end Kernel.MemberEntry
