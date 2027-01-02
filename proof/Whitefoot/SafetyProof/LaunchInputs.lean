module

public import Whitefoot.OwnProofs.FrameKept
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.MemberSteps
public import Whitefoot.CallProof.Beginnings
public import Whitefoot.ConcurrencyProof.FrameReach
public import Whitefoot.ConcurrencyProof.MemberRestrict
public import Whitefoot.ReadyArrivalsProof
public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.DescribeProof.Expressions.HolderReads
public import Whitefoot.DescribeProof.LoopRows
public import Whitefoot.SourceCopies
public import Whitefoot.OwnProofs.RowPart
public import Whitefoot.SafetyProof.LaunchTrace
public import Whitefoot.SafetyProof.Contexts
public import Whitefoot.SourceHandles

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- One read of the actual preparation, with the home of the frame
that launches. No intervening step of this strand can replace its continuation. -/
def ReadAt (code : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (j : Nat) (st : Strand SourcePt) (g : Frame SourcePt) (x : String) (v : Held)
    (n : Nat) (r : Root) : Prop :=
  ∃ parent frame fs home names before after, ∃ next : List (String × Held) → SourcePt,
    n < j ∧ (ms n).strand? st.id = some parent ∧
    stepBy code env (ms n) st.id = some (ms (n+1)) ∧
    (∀ l, n < l → l < j → (ms l).strand? st.id = some st) ∧
    parent.frames = frame :: fs ∧ (∀ z, home z = homeIn frame.point.inside g.act z) ∧
    RowPrefix parent.reach (Code.rowAt code frame.point frame.act) (ms n).store
      (readRefs home names [] fun refs => .finish (.goto (next refs))) (ms n).store before ∧
    execRow parent.reach (readRefs home names [] fun refs => .finish (.goto (next refs)))
      (ms n).store before = .ok (ms n).store after (.goto g.point) ∧
    (∀ refs, ∃ bounds inside, (next refs).caller = some (.launch bounds refs inside)) ∧
    parent.reached (Place.binding (home x) x) = ⟨r, []⟩ ∧
    (x,v) ∈ g.point.refs

theorem ReadAt.lookup {x : String} {v : Held} {n : Nat} {r : Root}
    (read : ReadAt code env ms j st g x v n r) :
    (ms n).store.get? ⟨r, []⟩ = some v ∧
      x.startsWith copyPrefix = false ∧ v.targets.isSome = true := by
  obtain ⟨parent, frame, fs, home, names, before, after, next, _, _, _, _, _, _, _, row, caller, homeEq, mem⟩ := read
  obtain ⟨more, dest, _, reads⟩ := prepared row
  rw [List.nil_append] at dest
  obtain ⟨bounds, inside, saved⟩ := caller more
  rw [dest, SourcePt.refs, saved] at mem
  obtain ⟨listed, filter⟩ := List.mem_filter.mp mem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at filter
  rw [← homeEq]
  exact ⟨reads x v listed, filter.1.2, filter.1.1⟩

/-- A direct launch has no saved references. Otherwise retain the
physical root of each read, independently of later name shadowing. -/
def Preparation (code : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (j : Nat) (st : Strand SourcePt) (g : Frame SourcePt) : Prop :=
  ∀ x v, (x,v) ∈ g.point.refs → ∃ n r, ReadAt code env ms j st g x v n r

theorem Preparation.lookup (prep : Preparation code env ms j st g)
    {x : String} {v : Held} (mem : (x,v) ∈ g.point.refs) :
    ∃ n r, ReadAt code env ms j st g x v n r ∧ (ms n).store.get? ⟨r, []⟩ = some v ∧
      x.startsWith copyPrefix = false ∧ v.targets.isSome = true := by
  obtain ⟨n,r,read⟩ := prep x v mem
  exact ⟨n,r,read,read.lookup⟩

/-- For both kinds of site, the saved values form the suffix of each
argument list. A private input earlier in the list cannot shadow one. -/
theorem savedSuffix (L : MemberLaunch code env ms p j st g es cs q y k) :
    ∃ args, (es[k.index]'L.index).2 = args ++ g.point.refs := by
  obtain ⟨s, site, ⟨f, fn, made⟩, _, _⟩ := sourceLaunchRow L
  cases form : s.form with
  | run =>
    obtain ⟨_, _, _, _, member⟩ := runAt L site form
    unfold siteMember at member
    repeat' split at member
    all_goals first | (cases member; done) | (injection member with eq; rw [← eq]; exact ⟨_, rfl⟩)
  | loop | certified =>
    rw [form] at made
    obtain ⟨pi, _, each⟩ := made
    obtain ⟨v, args⟩ := each _ (List.getElem_mem L.index)
    rw [args]
    exact ⟨_ :: _, rfl⟩

private theorem laterFrames (o : StrandId) (d z : Nat) (below : z < d)
    (es : Entries) (x : String) :
    NoRebind (.binding (o ++ [z], 0) x) (Launch.orderedBindings o d es) := by
  induction es generalizing d with
  | nil => intro ts b; simp [Launch.orderedBindings, Launch.column]
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    intro ts b mem
    change _ ∈ bindEvents (o ++ [d], 0) args ++ Launch.orderedBindings o (d+1) es at mem
    rcases List.mem_append.mp mem with here | later
    · obtain ⟨⟨name, v⟩, _, eq⟩ := List.mem_filterMap.mp here
      cases h : v.targets <;> simp [h, Nat.ne_of_gt below] at eq
    · exact ih (d+1) (by omega) ts b later

theorem orderedSplit (o : StrandId) (d index : Nat) (es : Entries)
    (pt : SourcePt) (args : List (String × Held)) (x : String)
    (atIndex : es[index]? = some (pt, args)) :
    ∃ before after, Launch.orderedBindings o d es =
      before ++ bindEvents (o ++ [d + index], 0) args ++ after ∧
      NoRebind (.binding (o ++ [d + index], 0) x) after := by
  induction es generalizing d index with
  | nil => simp at atIndex
  | cons e es ih =>
    obtain ⟨p, inputs⟩ := e
    have unfoldHead : Launch.orderedBindings o d ((p,inputs)::es) =
        bindEvents (o ++ [d], 0) inputs ++ Launch.orderedBindings o (d+1) es := rfl
    rw [unfoldHead]
    cases index with
    | zero =>
      cases atIndex
      exact ⟨[], _, rfl, laterFrames o (d+1) d (by omega) es x⟩
    | succ i =>
      obtain ⟨before, after, split, quiet⟩ := ih (d+1) i atIndex
      rw [show d + i.succ = d + 1 + i by omega]
      refine ⟨bindEvents (o ++ [d], 0) inputs ++ before, after, ?_, quiet⟩
      simp only [split, List.append_assoc]

/-- Follow the binding at the read backwards. Each copy has the
last record of its own indexed launch, still current at the read.
Only the original root at the original event can end the chain. -/
inductive Copies (code : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (root : Root) (x : String) (v : Held) (ts : List Place) (i bound : Nat) :
    Nat → Root → Prop where
  | original (record : lastBind (ms bound).trace root = some (i, ts, v.support)) :
      Copies code env ms root x v ts i bound bound root
  | copy {n j p st g es cs q y k prior rest d fromN fromRoot}
      (launch : MemberLaunch code env ms p j st g es cs q y k)
      (earlier : j < n)
      (saved : g.point.refs = prior ++ (x,v)::rest) (last : x ∉ rest.map Prod.fst)
      (read : ReadAt code env ms j st g x v fromN fromRoot)
      (source : Copies code env ms root x v ts i bound fromN fromRoot)
      (born : lastBind (ms (j+1)).trace (.binding (y,0) x) = some (d,ts,v.support))
      (fresh : (ms j).trace.size ≤ d)
      (current : lastBind (ms n).trace (.binding (y,0) x) = some (d,ts,v.support)) :
      Copies code env ms root x v ts i bound n (.binding (y,0) x)
  | ordered {n j st g es cs q fs prior rest d fromN fromRoot index entry args act}
      (running : Launch.Running code env (ms j) st g fs (ms j).store [] (.overlap es cs q))
      (choice : env.overlap g.origin ((ms j).counts g.origin).sites = false)
      (step : stepBy code env (ms j) st.id = some (ms (j+1)))
      (earlier : j < n)
      (member : es[index]? = some (entry, args ++ g.point.refs))
      (frame : act = (g.origin ++ [((ms j).counts g.origin).started + index], 0))
      (saved : g.point.refs = prior ++ (x,v)::rest) (last : x ∉ rest.map Prod.fst)
      (read : ReadAt code env ms j st g x v fromN fromRoot)
      (source : Copies code env ms root x v ts i bound fromN fromRoot)
      (installed : (ms (j+1)).store.root? (.binding act x) = some v)
      (born : lastBind (ms (j+1)).trace (.binding act x) = some (d,ts,v.support))
      (fresh : (ms j).trace.size ≤ d)
      (current : lastBind (ms n).trace (.binding act x) = some (d,ts,v.support)) :
      Copies code env ms root x v ts i bound n (.binding act x)

/-- Every index in the ordered batch, including a waiting frame,
has fresh storage with the last argument of this name installed. -/
theorem orderedArgument {fs : List (Frame SourcePt)} {index : Nat} {entry : SourcePt}
    {args prior rest : List (String × Held)} {x : String} {v : Held}
    (running : Launch.Running code env (ms j) st g fs (ms j).store [] (.overlap es cs q))
    (choice : env.overlap g.origin ((ms j).counts g.origin).sites = false)
    (step : stepBy code env (ms j) st.id = some (ms (j+1)))
    (reach : Reaches code env (Machine.start code) (ms j))
    (member : es[index]? = some (entry, args ++ g.point.refs))
    (saved : g.point.refs = prior ++ (x,v)::rest) (last : x ∉ rest.map Prod.fst) :
    let act : ActId := (g.origin ++ [((ms j).counts g.origin).started + index], 0)
    act ∉ (ms j).store.acts ∧ act ∈ (ms (j+1)).store.acts ∧
      (ms (j+1)).store.root? (.binding act x) = some v := by
  have batch := (Launch.orderedLaunch (Launch.reachedValid reach) running choice step).1
  have atIndex := batch.entry index _ member
  refine ⟨atIndex.2.1, atIndex.2.2.1, ?_⟩
  have get := batch.argsAll index _ member x (by simp)
  rw [get]
  change (bindArgs {} _ (args ++ g.point.refs)).root? _ = _
  rw [saved, ← List.append_assoc]
  exact lastArgument _ _ _ _ _ _ last

#print axioms orderedArgument

/-- Construct the copy edge at the instant the ordered member is installed.
The index counts emitted records, including those of preceding frames. -/
theorem orderedInstalled {fs : List (Frame SourcePt)} {index : Nat} {entry : SourcePt}
    {args prior rest : List (String × Held)} {x : String} {v : Held} {ts : List Place}
    (running : Launch.Running code env (ms j) st g fs (ms j).store [] (.overlap es cs q))
    (choice : env.overlap g.origin ((ms j).counts g.origin).sites = false)
    (step : stepBy code env (ms j) st.id = some (ms (j+1)))
    (reach : Reaches code env (Machine.start code) (ms j))
    (member : es[index]? = some (entry, args ++ g.point.refs))
    (saved : g.point.refs = prior ++ (x,v)::rest) (last : x ∉ rest.map Prod.fst)
    (targets : v.targets = some ts) :
    let act : ActId := (g.origin ++ [((ms j).counts g.origin).started + index], 0)
    (ms (j+1)).store.root? (.binding act x) = some v ∧
      ∃ d, (ms j).trace.size ≤ d ∧
        lastBind (ms (j+1)).trace (.binding act x) = some (d,ts,v.support) := by
  have installed := (orderedArgument (ms := ms) (j := j) running choice step reach member saved last).2.2
  have on_ := (FrameReach.struct_reaches reach).inv.record
  obtain ⟨origin, history⟩ := Launch.orderedHistory running choice step on_
  obtain ⟨before, after, split, quiet⟩ :=
    orderedSplit g.origin ((ms j).counts g.origin).started index es entry _ x member
  rw [saved, ← List.append_assoc] at split
  rw [split] at history
  have born := orderedRecord (ms j).trace st.id origin
    (g.origin ++ [((ms j).counts g.origin).started + index], 0)
    before after (args ++ prior) x v rest ts targets last quiet
  unfold Creation.appendEvents at born
  rw [← history] at born
  exact ⟨installed, _, by omega, born⟩

#print axioms orderedInstalled

theorem Copies.installOrdered {fs : List (Frame SourcePt)} {index : Nat} {entry : SourcePt}
    {args prior rest : List (String × Held)} {x : String} {v : Held} {ts : List Place}
    {root physical : Root} {i bound fromN : Nat}
    (running : Launch.Running code env (ms j) st g fs (ms j).store [] (.overlap es cs q))
    (choice : env.overlap g.origin ((ms j).counts g.origin).sites = false)
    (step : stepBy code env (ms j) st.id = some (ms (j+1)))
    (reach : Reaches code env (Machine.start code) (ms j))
    (member : es[index]? = some (entry, args ++ g.point.refs))
    (saved : g.point.refs = prior ++ (x,v)::rest) (last : x ∉ rest.map Prod.fst)
    (read : ReadAt code env ms j st g x v fromN physical)
    (source : Copies code env ms root x v ts i bound fromN physical)
    (targets : v.targets = some ts) :
    Copies code env ms root x v ts i bound (j+1)
      (.binding (g.origin ++ [((ms j).counts g.origin).started + index], 0) x) := by
  obtain ⟨installed, d, fresh, born⟩ :=
    orderedInstalled (ms := ms) (j := j) running choice step reach member saved last targets
  exact .ordered running choice step (Nat.lt_succ_self j) member rfl saved last read source
    installed born fresh born

#print axioms Copies.installOrdered

variable {R : Reader} {w : Witness R} {src : SourceProgram}

def Provenance (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (j : Nat) (st : Strand SourcePt)
    (g : Frame SourcePt) (x : String) (v : Held) (root : Root) (i : Nat) (ts : List Place) : Prop :=
  ∃ n r bound first state, ReadAt code env ms j st g x v n r ∧
    Copies code env ms root x v ts i bound n r ∧
    BindingSource w src code env ms bound root v ts i first state

/-- The binding `r` read at machine `n` goes back, launch by launch, to the
binding `root`, which a source event, the begin of an atomic statement or a
parameter made at index `i`. -/
def Sourced (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (root : Root) (x : String) (v : Held)
    (ts : List Place) (i n : Nat) (r : Root) : Prop :=
  ∃ bound, Copies code env ms root x v ts i bound n r ∧
    ∃ first state, BindingSource w src code env ms bound root v ts i first state

/-- One original binding followed by its trail to the launch is selected there
and has its source. -/
theorem Trail.sourced {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {j n i bound : Nat}
    {root r : Root} {x : String} {v : Held} {ts : List Place} {h : Holder R.BodyTy} {t : History}
    {a : AState R.BodyTy} (path : Trail w src code env ms j root ts v i bound h t a)
    (ok : h.invalid = none) (mem : h ∈ a.holders) (copies : Copies code env ms root x v ts i bound n r) :
    Selected root ts v.support i t ∧ Sourced w src code env ms root x v ts i n r := by
  obtain ⟨selected, origin⟩ := path.selection ok mem
  exact ⟨selected, bound, copies, origin⟩

structure Origin (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (j : Nat) (st : Strand SourcePt)
    (g : Frame SourcePt) (x : String) (v : Held) (c : Ctx R.BodyTy) (a : AState R.BodyTy)
    (place : RPlace R.BodyTy) (root : Root) (i : Nat) (ts : List Place) : Prop where
  holder : holderOf c place = some x
  checked : placeRejection c a place = none
  live : (ms j).store.rootExists root = true
  targets : v.targets = some ts
  selected : Selected root ts v.support i (ms j).trace
  history : ∀ n r, ReadAt code env ms j st g x v n r → Sourced w src code env ms root x v ts i n r

theorem savedSelection (L : MemberLaunch code env ms p j st g es cs q y k)
    (prep : Preparation code env ms j st g)
    {x : String} {v : Held} {c : Ctx R.BodyTy} {a : AState R.BodyTy}
    {place : RPlace R.BodyTy} {root : Root} {i : Nat} {ts : List Place}
    (origin : Origin w src code env ms j st g x v c a place root i ts)
    {prior rest : List (String × Held)} (saved : g.point.refs = prior ++ (x,v)::rest)
    (last : x ∉ rest.map Prod.fst) :
    Provenance w src code env ms j st g x v root i ts ∧
    Selected root ts v.support i (ms (j+1)).trace ∧
    (ms (j+1)).store.root? (.binding (y,0) x) = some v ∧
    ∃ d, Selected (.binding (y,0) x) ts v.support d (ms (j+1)).trace := by
  obtain ⟨n,r,read,_,plain,_⟩ :=
    prep.lookup (x := x) (v := v) (by rw [saved]; simp)
  obtain ⟨args, suffix⟩ := savedSuffix L
  rw [saved, ← List.append_assoc] at suffix
  obtain ⟨bound, chain, first, state, formation⟩ := origin.history n r read
  exact ⟨⟨n,r,bound,first,state,read,chain,formation⟩,
    preservedSelection L origin.live origin.selected,
    installedSelection L _ _ _ _ suffix last plain ts origin.targets⟩

/-- At the access cut, use the original binding tracked by the copies.
The private record is evidence of installation only. -/
theorem Copies.useAtCut {n bound i : Nat} {root physical : Root} {x : String}
    {v : Held} {ts : List Place} {h : Holder R.BodyTy} {a : AState R.BodyTy}
    {strand : StrandId} {frame : Frame SourcePt} {place : Place} {next : Held → Row SourcePt}
    {access : Access}
    {store : Store} {events : List RowEvent}
    (copies : Copies code env ms root x v ts i bound n physical)
    (running : RunningFrame code env (ms n) strand st frame)
    (quiet : NoRebind physical (events.map RowEvent.toEvKind))
    (targets : v.targets = some ts)
    (cut : RowPrefix st.reach (Code.rowAt code frame.point frame.act) (ms n).store (.read place next) store events)
    (atPlace : access = { kind := .read, place := place.redirectBy st.reach.redirect })
    (binding : access.place = ⟨physical, []⟩)
    (allowed : access.defined store st.reach.holding = true)
    (lookup : store.root? physical = some v)
    (path : Trail w src code env ms n root ts v i bound h
      ((ms n).emit strand (events.map RowEvent.toEvKind)).trace a)
    (ok : h.invalid = none) (mem : h ∈ a.holders) :
    (∃ first state, BindingSource w src code env ms bound root v ts i first state) ∧
    (∀ candidate index, useAt ((ms n).emit strand (events.map RowEvent.toEvKind)).trace
      root i v candidate index = true ↔ candidate = root ∧ index = i) ∧
    (∃ d, lastBind ((ms n).emit strand (events.map RowEvent.toEvKind)).trace physical =
      some (d, ts, v.support)) ∧
    (ms n).strand? strand = some st ∧
    RowPrefix st.reach (Code.rowAt code frame.point frame.act) (ms n).store
      (next v) store (events ++ [.access access none]) := by
  obtain ⟨sel, source⟩ := path.selection ok mem
  have get : store.get? access.place = some v := by
    rw [binding]
    exact lookup
  refine ⟨source, ?_, ?_, running.2.2.1, cut.step (.read atPlace allowed get)⟩
  · intro candidate index
    rw [useAt_iff targets]
    exact ⟨fun test => ⟨test.1, test.2.1⟩, fun test => ⟨test.1, test.2, sel⟩⟩
  · have keep : lastBind ((ms n).emit strand (events.map RowEvent.toEvKind)).trace physical =
        lastBind (ms n).trace physical := by
      unfold Machine.emit
      split
      · exact noRebind_last _ _ _ _ _ quiet
      · rfl
    rw [keep]
    cases copies with
    | original record => exact ⟨_, record⟩
    | copy _ _ _ _ _ _ _ _ current => exact ⟨_, current⟩
    | ordered _ _ _ _ _ _ _ _ _ _ _ _ _ current => exact ⟨_, current⟩

/-- At the access cut, after a write in the same row has bound the holder again.
The evidence is taken anew: the record is the one that write emitted, it is the
one the node's capture describes, and no earlier record passes. What is left to
ask of a use is that nothing since has ended that selection. Only the prefix of
the row counts, so the row need not complete, nor this read succeed. -/
theorem reboundAtCut {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty}
    {frames : List (Frame SourcePt)} {val : Valuation} {act : ActId} {stores : Nat → Option Store}
    {a : AState Ty} {node : Node Ty} {n : Nat} {v : Held} {ts : List Place} {b : RefCapture Ty}
    {strand : StrandId} {frame : Frame SourcePt} {row : Row SourcePt} {write : Access}
    {store : Store} {before after : List RowEvent}
    (running : RunningFrame code env (ms n) strand st frame)
    (tried : (Code.rowAt code frame.point frame.act).attemptsAll st.reach
      (attemptRealizes c prog nodeOf st.reach frames val (ms n).store act stores a node) (ms n).store [] = true)
    (cut : RowPrefix st.reach (Code.rowAt code frame.point frame.act) (ms n).store row store
      (before ++ (RowEvent.ofWrite write ⟨.binding act b.name, []⟩ v ++ after)))
    (targets : v.targets = some ts)
    (quiet : NoRebind (.binding act b.name) (after.map RowEvent.toEvKind))
    (capture : let bs := nodeCaptures c val act stores a node.evs
      bs[captureSlot act bs (before ++ (RowEvent.ofWrite write ⟨.binding act b.name, []⟩ v ++ after))
        (before.length + 1)]? = some b) :
    let trace := ((ms n).emit strand
      ((before ++ (RowEvent.ofWrite write ⟨.binding act b.name, []⟩ v ++ after)).map RowEvent.toEvKind)).trace
    let new := (ms n).trace.size + before.length + 1
    lastBind trace (.binding act b.name) = some (new, ts, v.support) ∧
    b.matchesRecord c.tc val (ms n).store act ts v.support = true ∧
    ∀ i candidate index, useAt trace (.binding act b.name) i v candidate index = true ↔
      candidate = .binding act b.name ∧ index = i ∧ i = new ∧ refValid trace (.binding act b.name) = true := by
  intro trace new
  have on_ := (FrameReach.struct_reaches running.1).inv.record
  have last : lastBind trace (.binding act b.name) = some (new, ts, v.support) := by
    have grown : trace = Creation.appendEvents (ms n).trace strand ((ms n).originOf strand)
        ((before ++ (RowEvent.ofWrite write ⟨.binding act b.name, []⟩ v ++ after)).map RowEvent.toEvKind) := by
      change ((ms n).emit strand _).trace = _
      rw [Machine.emit, ite_eq_left on_]
      rfl
    rw [grown, List.map_append, Creation.append_more, writeRecord _ _ _ _ _ _ _ targets _ quiet]
    simp [Creation.appendEvents, new]
  refine ⟨last, ?_, fun i candidate index => ?_⟩
  · refine attemptedCapture (Row.attempts_here (cut.attemptsAll tried)) ?_ capture
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp [RowEvent.ofWrite, targets]
  · rw [useAt_iff targets]
    constructor
    · rintro ⟨same, at_, sel⟩
      have eq := Option.some.inj (last.symm.trans sel.recorded)
      exact ⟨same, at_, (Prod.mk.inj eq).1.symm, sel.valid⟩
    · rintro ⟨same, at_, rfl, valid⟩
      exact ⟨same, at_, last, valid⟩

#print axioms reboundAtCut
#print axioms Copies.useAtCut
#print axioms ReadAt.lookup
#print axioms Preparation.lookup
#print axioms savedSuffix
#print axioms savedSelection
#print axioms Trail.sourced

end Kernel.MemberEntry

namespace Kernel.MemberEntry

/-- A preparation reads the holder itself. Its target need not be usable. -/
def holderRead (r : StrandReach) (home : String → ActId) (x : String) : Access :=
  { kind := .read, place := (Place.binding (home x) x).redirectBy r.redirect }

/-- Each name has a value the strand may read, at entry, before the first
attempt. -/
structure SavedReads (r : StrandReach) (s : Store) (home : String → ActId)
    (names : List String) (value : String → Held) : Prop where
  allowed : ∀ x ∈ names, (holderRead r home x).defined s r.holding = true
  lookup : ∀ x ∈ names, s.get? (holderRead r home x).place = some (value x)

/-- And each of the values is a reference. -/
structure PreparedReads (r : StrandReach) (s : Store) (home : String → ActId)
    (names : List String) (value : String → Held) : Prop extends SavedReads r s home names value where
  reference : ∀ x ∈ names, (value x).targets.isSome = true

variable {r : StrandReach} {s : Store} {home : String → ActId} {names : List String}
  {value : String → Held}

/-- On an ordered strand only the holder needs to be present.
No assumption about the validity of its target enters the permission. -/
theorem SavedReads.ofBindings (straight : r.redirect = [])
    (live : ∀ x ∈ names, home x ∈ s.acts)
    (bound : ∀ x ∈ names, s.root? (.binding (home x) x) = some (value x)) :
    SavedReads r s home names value := by
  have get : ∀ x ∈ names, s.get? (holderRead r home x).place = some (value x) := by
    intro x hx
    rw [holderRead, straight]
    exact bound x hx
  refine ⟨?_, get⟩
  intro x hx
  have exists_ : s.placeExists (holderRead r home x).place = true := by
    rw [holderRead, straight]
    change s.placeExists (Place.binding (home x) x) = true
    simp [Store.placeExists, Store.rootExists, Place.binding, live x hx]
  have allowed : (holderRead r home x).admitted r.holding = true := by
    rw [holderRead, straight]
    rfl
  rw [Access.defined, exists_, Store.holds, get x hx, allowed]
  simp

/-- What a later preparation finds after a hand-back and the end of the
member's activation: the member's value where the hand-back wrote it, and the
value the outer variable had before, or none, everywhere else. -/
theorem returnedLookup {w : MemberAt} {own a : ActId}
    {inside : Option MemberAt} {names : List String} {x : String}
    {before written : Store} {reach : StrandReach} {events : List RowEvent}
    (plain : reach.redirect = [])
    (ran : execRow reach (w.handBack own) before [] = .ok written events (.ret []))
    (outer : w.outer = outerNames inside a names) (mem : x ∈ names)
    (outside : homeIn inside a x ≠ own) :
    let old := before.root? (.binding (homeIn inside a x) x)
    let new := (written.dropActivation own).root? (.binding (homeIn inside a x) x)
    if x ∈ w.bound.filter (fun n => (Place.binding own n).outsideCopies) then
      ∃ v, before.root? (.binding own x) = some v ∧
        new = if DescribeProof.Loop.departing own v then old else some v
    else new = old := by
  dsimp only
  rw [FrameStep.root?_drop_other _ _ (fun _ eq => outside (Root.binding.inj eq).1)]
  by_cases sent : x ∈ w.bound.filter (fun n => (Place.binding own n).outsideCopies)
  · rw [ite_eq_left sent]
    exact DescribeProof.Loop.handBack_lookup plain ran outer mem sent
  · rw [ite_eq_right sent]
    exact (DescribeProof.Loop.handBack plain ran).2.keeps _ (by
      intro y hy eq
      exact sent ((Root.binding.inj eq).2.symm ▸ hy))

#print axioms returnedLookup

/-- A missing binding cannot provide preparation evidence, even at a
later index whose predecessors have already been read. -/
theorem SavedReads.missing {x : String} (mem : x ∈ names)
    (absent : s.get? (holderRead r home x).place = none) :
    ¬ SavedReads r s home names value := by
  intro h
  rw [h.lookup x mem] at absent
  cases absent

theorem PreparedReads.prepared (h : PreparedReads r s home names value)
    (next : List (String × Held) → SourcePt) (seen : List (String × Held)) :
    Row.Prepared r s (readRefs home names seen fun xs => .finish (.goto (next xs))) := by
  induction names generalizing seen with
  | nil => exact .finish _
  | cons x xs ih =>
    have hx : x ∈ x :: xs := List.mem_cons_self
    rw [readRefs]
    refine .read (h.allowed x hx) (h.lookup x hx) (h.reference x hx) (ih ?_ _)
    exact ⟨⟨fun y hy => h.allowed y (List.mem_cons_of_mem _ hy),
      fun y hy => h.lookup y (List.mem_cons_of_mem _ hy)⟩,
      fun y hy => h.reference y (List.mem_cons_of_mem _ hy)⟩

/-- All cuts use the entry store, including a cut after repeated reads. -/
theorem PreparedReads.starts (h : PreparedReads r s home names value)
    (next : List (String × Held) → SourcePt) {row : Row SourcePt} {u : Store} {acc : List RowEvent}
    (path : RowPrefix r (readRefs home names [] fun xs => .finish (.goto (next xs))) s row u acc) :
    row.StartsDefined r u := by
  exact (h.prepared next []).starts path

/-- The continuation receives exactly the values read, in source order. -/
theorem SavedReads.run (h : SavedReads r s home names value)
    (next : List (String × Held) → SourcePt) (seen : List (String × Held)) (before : List RowEvent) :
    execRow r (readRefs home names seen fun xs => .finish (.goto (next xs))) s before =
      .ok s (before ++ names.map (fun x => RowEvent.access (holderRead r home x) none))
        (.goto (next (seen ++ names.map (fun x => (x, value x))))) := by
  induction names generalizing seen before with
  | nil => simp [readRefs, execRow]
  | cons x xs ih =>
    have hx : x ∈ x :: xs := List.mem_cons_self ..
    have tail : SavedReads r s home xs value :=
      ⟨fun y hy => h.allowed y (List.mem_cons_of_mem _ hy),
       fun y hy => h.lookup y (List.mem_cons_of_mem _ hy)⟩
    have allowed := h.allowed x hx
    have lookup := h.lookup x hx
    unfold holderRead at allowed lookup
    rw [readRefs, execRow]
    simp only [allowed, lookup, ih tail, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append, holderRead]

/-- The local stop exclusion applies before any launch has occurred. -/
theorem PreparedReads.not_stuck (h : PreparedReads r s home names value)
    (next : List (String × Held) → SourcePt) :
    ∀ why, execRow r (readRefs home names [] fun refs => .finish (.goto (next refs))) s [] =
      .stuck why → stuckOwner why ≠ some .ownership :=
  Row.not_stuck (fun _ _ _ path => h.starts next path) _ _ _ .entry

/-- Recover the list independently of the member table. In particular,
agreement among all the members cannot hide an omitted reference. -/
theorem PreparedReads.saved {f : SourceFn} {site : SourceSite} {pt : SourcePt}
    (h : PreparedReads r s home (usedRefs f site.positions) value)
    (straight : r.redirect = []) (plain : StorePlain s) (decl : FnNames f)
    {after : Store} {events : List RowEvent} {q : SourcePt}
    (ran : execRow r (readRefs home (usedRefs f site.positions) [] fun refs =>
      .finish (.goto { pt with caller := some (.launch none refs pt.inside) })) s [] =
        .ok after events (.goto q)) :
    after = s ∧ events = (usedRefs f site.positions).map (fun x => .access (holderRead r home x) none) ∧
      q.refs = (usedRefs f site.positions).map (fun x => (x, value x)) := by
  have result := h.run (fun refs => { pt with caller := some (.launch none refs pt.inside) }) [] []
  rw [result, List.nil_append, List.nil_append] at ran
  cases ran
  refine ⟨rfl, rfl, SourceCopies.preparedRefs (site := site) (home := home) decl
    (by simp [List.map_map, Function.comp_def]) plain ?_ ?_⟩
  · intro z mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    have got := h.lookup x hx
    rw [holderRead, straight] at got
    exact got
  · intro z mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact h.reference x hx

/-- The direct and nested member constructors append the same complete
list, even for a member that will wait before executing. -/
theorem memberInputs {prm : RowParams} {src : Source} {f : SourceFn} {site : SourceSite}
    {q : SourcePt} {act : ActId} {entries : List (SourcePt × List (String × Held))}
    (saved : q.refs = (usedRefs f site.positions).map (fun x => (x, value x)))
    (made : site.positions.mapM (siteMember prm src site f q.inside act q.refs) = .ok entries)
    {entry : SourcePt × List (String × Held)} (mem : entry ∈ entries) :
    ∃ p ∈ site.positions, ∃ pi, posInfo f p = some pi ∧
      let refs := (usedRefs f site.positions).map (fun x => (x, value x))
      let w := runMember site.fn f q.inside act p pi (refs.map Prod.fst)
      entry = if q.inside.isNone && callStatement prm src pi.stmt then
        (site.entry act p, memberBindings act pi ++ refs)
      else (w.next { fn := site.fn, pos := p }, w.inputs ++ refs) := by
  obtain ⟨p, hp, built⟩ := SourceCopies.mapM_ok_mem made entry mem
  rw [saved] at built
  unfold siteMember at built
  cases info : posInfo f p with
  | none => simp [info] at built
  | some pi =>
    refine ⟨p, hp, pi, info, ?_⟩
    cases moves : partMove? pi.scope pi.stmt with
    | some _ => simp [info, moves] at built
    | none =>
      cases leads : site.leadsOn f p with
      | false => simp [info, moves, leads] at built
      | true =>
        by_cases call : (q.inside.isNone && callStatement prm src pi.stmt) = true <;>
          simpa [info, moves, leads, call] using built.symm

#print axioms PreparedReads.saved
#print axioms memberInputs
#print axioms SavedReads.ofBindings
#print axioms PreparedReads.starts
#print axioms SavedReads.run
#print axioms PreparedReads.not_stuck

end Kernel.MemberEntry
