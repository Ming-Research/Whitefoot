module

public import Whitefoot.DescribeProof.Expressions.RowReads
public import Whitefoot.SafetyProof.MemberFirstRow
public import Whitefoot.SafetyProof.SourceValues
public import Whitefoot.OwnProofs.RowKept

@[expose] public section


namespace Kernel.MemberEntry
open CallProof Creation

variable {R : Reader} {src : SourceProgram} {w : Witness R} {env : Env}
  {ms : Nat → Machine SourcePt} {j : Nat} {code : Started SiteCode}

/-- Correspondence for one event at the specified cut. At the first
event check the current node's windows too. The historical WindowAt
only covers completed steps. -/
def PrefixAction (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (j : Nat) (f : Frame SourcePt)
    (c : Ctx R.BodyTy) (input : AState R.BodyTy) (x : String) (ts : List Place)
    (support : RefSupport) (idx : Nat) (e : Event) : Prop :=
  ∃ a b tests h, RowEditEvents.Steps c a b tests ∧ h ∈ b.holders ∧
    h.name = x ∧ h.invalid = none ∧
    ActionMatches w src code env ms j idx e c a b h tests (.binding f.act x) ts support ∧
    (idx = (ms j).trace.size → ∀ node, c.body.nodes[c.node]? = some node →
      ∀ mid loc ty change xl, WindowIn c input node.evs ts support mid loc ty change xl
        (w.ownVal (ms j) f) (ms j).store f.act →
        ∃ front back, tests = front ++ back ∧ RowEditEvents.Steps c a mid front ∧
          WindowTransfer c mid b back h loc ty change xl ∧
          ∃ l ∈ h.targets, locHolds c.tc (w.ownVal (ms j) f) (ms j).store f.act l ts support.base = true ∧
            overlapsLoc c.tc c.proves l (xl.extend [.part ty .filled]) = true ∧
            mayProperPrefixAt c xl l = true)

variable {f : Frame SourcePt} {c : Ctx R.BodyTy} {a : AState R.BodyTy}
  {x : String} {ts : List Place} {support : RefSupport}

/-- A surviving removal must be indirect and justify every boundary
of the affected selection, even when it has no element addresses. -/
theorem PrefixAction.window {e : Event} {node : Node R.BodyTy} {mid : AState R.BodyTy}
    {loc : RPlace R.BodyTy} {ty : R.BodyTy} {xl : Loc R.BodyTy}
    (action : PrefixAction w src code env ms j f c a x ts support (ms j).trace.size e)
    (atNode : c.body.nodes[c.node]? = some node)
    (window : WindowIn c a node.evs ts support mid loc ty .removes xl
      (w.ownVal (ms j) f) (ms j).store f.act) :
    c.body.rowCalls.contains c.node = false ∧
    ∃ l, locHolds c.tc (w.ownVal (ms j) f) (ms j).store f.act l ts support.base = true ∧
      windowBounds mid xl l ≠ [] ∧ ∀ q ∈ windowBounds mid xl l, c.after q = true := by
  obtain ⟨_,_,_,_,_,mem,_,ok,_,windows⟩ := action
  obtain ⟨_,_,_,_,transfer,l,target,held,overlap,deeper⟩ := windows rfl node atNode _ _ _ _ _ window
  refine ⟨Bool.eq_false_iff.mpr (fun direct => transfer.noDirect direct ok mem), l, held, ?_⟩
  obtain ⟨resolved, _, _, _, rest⟩ := transfer
  exact postBounds ok (rest.survive ok mem).1 resolved target
    (Bool.and_eq_true_iff.mpr ⟨overlap,deeper⟩)

#print axioms PrefixAction.window

/-- A read changes neither the selection's binding record nor its validity. -/
theorem Selected.read {t : History} {d : Nat} {y o : StrandId} {ev : RowEvent}
    {root : Root} (initial : Selected root ts support d t) (read : ev.IsRead) :
    Selected root ts support d (t.push ⟨y,ev.toEvKind,o,false⟩) := by
  cases ev with
  | refBind => cases read
  | access acc value =>
    change acc.kind = .read at read
    constructor
    · rw [Creation.last_push]
      exact initial.recorded
    · rw [DescribeProof.valid_after_quiet (e := ⟨y,(RowEvent.access acc value).toEvKind,o,false⟩)
        (fun _ _ _ h => nomatch h) (by simp [RowEvent.toEvKind, invEvOf, read])
        (fun _ h => nomatch h)]
      exact initial.valid

/-- A read needs no edit correspondence but still counts toward the
index of a later edit, as does the second record of a reference write. -/
theorem Selected.through {t : History} {d : Nat} {y o : StrandId} {events : List RowEvent}
    (initial : Selected (.binding f.act x) ts support d t)
    (actions : ∀ left ev right, events = left ++ ev :: right →
      ¬ ev.IsRead → PrefixAction w src code env ms j f c a x ts support (t.size + left.length)
        ⟨y,ev.toEvKind,o,false⟩) :
    Selected (.binding f.act x) ts support d (appendEvents t y o (events.map RowEvent.toEvKind)) := by
  induction events generalizing t with
  | nil => simpa using initial
  | cons ev rest ih =>
    have nextSelected : Selected (.binding f.act x) ts support d (t.push ⟨y,ev.toEvKind,o,false⟩) := by
      by_cases read : ev.IsRead
      · exact initial.read read
      obtain ⟨_,_,_,_,steps,mem,_,ok,action,_⟩ := actions [] ev rest rfl read
      exact (initial.advance steps ok mem action).2
    rw [List.map_cons, append_cons]
    refine ih nextSelected ?_
    intro left next right split
    have matchNext := actions (ev :: left) next right (by rw [split]; rfl)
    simpa only [List.length_cons, Array.size_push, Nat.add_assoc, Nat.add_comm 1] using matchNext

variable {start : EntryStart} {received : start.Formed} {p : Nat}
  {st child : Strand SourcePt} {g : Frame SourcePt} {es : Entries} {cs : List Cell}
  {q : SourcePt} {y : StrandId} {k : MemberKey}
  {run : RunTo (R.started src start received) env ms p}
  {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}

/-- Use the last same-name input. The new binding has its own record,
independent of how long the original holder survives. -/
theorem firstReference (values : BirthValues w src start received run L)
    (look : (ms (j+1)).strand? y = some child) (top : child.frames.head? = some f)
    {prior rest : List (String × Held)} {v : Held} {place : RPlace R.BodyTy}
    (saved : g.point.refs = prior ++ (x,v)::rest) (last : x ∉ rest.map Prod.fst)
    (use : Uses w src (es[k.index]'L.index).1 c a place x)
    {row : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store row s events)
    (kept : ∀ acc ∈ RowEvent.accesses events, acc.writes = true → acc.place.root ≠ .binding (y,0) x)
    (actions : ∀ targets, v.targets = some targets → ∀ left ev right, events = left ++ ev :: right →
      ¬ ev.IsRead → PrefixAction w src (R.started src start received) env ms (j+1) f c a x targets v.support
        ((ms (j+1)).trace.size + left.length) ⟨y,ev.toEvKind,(ms (j+1)).originOf y,false⟩) :
    s.root? (.binding (y,0) x) = some v ∧
    ∃ targets d, v.targets = some targets ∧ Selected (.binding (y,0) x) targets v.support d
      ((ms (j+1)).afterRow y s events).trace := by
  obtain ⟨_,_,targets,held,_,_,installed,d,fresh⟩ := values.reference x v prior rest saved last c a place use
  have act : f.act = (y,0) := by
    rw [Option.some.inj (look.symm.trans values.child)] at top
    rw [← Option.some.inj top]
    exact congrArg (fun z => (z, (0 : Nat))) L.id.symm
  have on := (FrameStep.inv_reaches (run.started L.begins.lt)
    (FrameStep.inv_start (R.started src start received))).record
  refine ⟨(untouchedRoot path kept).trans installed, targets, d, held, ?_⟩
  rw [RowKept.trace_after _ on, ← act]
  rw [← act] at fresh
  exact fresh.through (actions targets held)

#print axioms firstReference

/-- Before the first edit the prefix itself supplies all preservation
conditions, even when the holder selects an empty range. -/
theorem firstReadReference (values : BirthValues w src start received run L)
    (look : (ms (j+1)).strand? y = some child) (top : child.frames.head? = some f)
    {prior rest : List (String × Held)} {v : Held} {place : RPlace R.BodyTy}
    (saved : g.point.refs = prior ++ (x,v)::rest) (last : x ∉ rest.map Prod.fst)
    (use : Uses w src (es[k.index]'L.index).1 c a place x)
    {row : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store row s events)
    (reads : ∀ ev ∈ events, ev.IsRead) :
    s.root? (.binding (y,0) x) = some v ∧
    ∃ targets d, v.targets = some targets ∧ Selected (.binding (y,0) x) targets v.support d
      ((ms (j+1)).afterRow y s events).trace := by
  apply firstReference values look top saved last use path
  · intro acc mem writes
    obtain ⟨ev, he, eq⟩ := List.mem_filterMap.mp mem
    have read := reads ev he
    cases ev with
    | refBind => cases read
    | access a v =>
      change some a = some acc at eq
      have same := Option.some.inj eq
      subst acc
      change a.kind = .read at read
      simp [Access.writes, read] at writes
  · intro targets _ left ev right split edit
    exact (edit (reads ev (by rw [split]; simp))).elim

#print axioms firstReadReference

end Kernel.MemberEntry
