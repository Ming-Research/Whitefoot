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

/-- One read of the actual preparation, with the home chosen by the
row. No intervening step of this strand can replace its continuation. -/
def ReadAt (code : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (j : Nat) (st : Strand SourcePt) (g : Frame SourcePt) (x : String) (v : Held)
    (n : Nat) (r : Root) : Prop :=
  ∃ parent frame fs home names before after, ∃ next : List (String × Held) → SourcePt,
    n < j ∧ (ms n).strand? st.id = some parent ∧
    stepBy code env (ms n) st.id = some (ms (n+1)) ∧
    (∀ l, n < l → l < j → (ms l).strand? st.id = some st) ∧
    parent.frames = frame :: fs ∧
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
  obtain ⟨parent, frame, fs, home, names, before, after, next, _, _, _, _, _, _, row, caller, homeEq, mem⟩ := read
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

/-- The history needed just to copy a binding. A write starts a
new history even when it writes the same value. No constructor asks
whether the target survived. -/
inductive HolderHistory (b : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (x : String) : Nat → ActId → Held → Prop where
  | parameter {j entry act args t s o prior rest v ts}
      (site : ParameterSite b env ms j entry act args t s o)
      (argsAt : args = prior ++ (x,v) :: rest) (last : x ∉ rest.map Prod.fst)
      (targets : v.targets = some ts) : HolderHistory b env ms x j act v
  | write {j st f fs store events ctl before prior p v next a added after act}
      (running : Launch.Running b env (ms j) st f fs store events ctl)
      (step : stepBy b env (ms j) st.id = some (ms (j+1)))
      (cut : RowPrefix st.reach (Code.rowAt b f.point f.act) (ms j).store
        (.write p v next) before prior)
      (move : RowAdvance st.reach (.write p v next) before a added next after)
      (dest : a.place = Place.binding act x) (ref : v.targets.isSome = true)
      (kept : (ms (j+1)).store.root? (.binding act x) = after.root? (.binding act x)) :
      HolderHistory b env ms x (j+1) act v
  | install {j st g fs es cs q index entry args prior rest v}
      (running : Launch.Running b env (ms j) st g fs (ms j).store [] (.overlap es cs q))
      (choice : env.overlap g.origin ((ms j).counts g.origin).sites = false)
      (step : stepBy b env (ms j) st.id = some (ms (j+1)))
      (member : es[index]? = some (entry, args ++ g.point.refs))
      (saved : g.point.refs = prior ++ (x,v)::rest) (last : x ∉ rest.map Prod.fst)
      (ref : v.targets.isSome = true) :
      HolderHistory b env ms x (j+1) (g.origin ++ [((ms j).counts g.origin).started + index], 0) v
  | keep {j act v} (earlier : HolderHistory b env ms x j act v)
      (same : (ms (j+1)).store.root? (.binding act x) = (ms j).store.root? (.binding act x)) :
      HolderHistory b env ms x (j+1) act v

theorem HolderHistory.lookup {x : String} {act : ActId} {v : Held}
    (history : HolderHistory code env ms x j act v) (run : RunTo code env ms p) (le : j ≤ p) :
    (ms j).store.root? (.binding act x) = some v ∧ v.targets.isSome = true := by
  induction history with
  | parameter site argsAt last targets =>
    exact ⟨(site.argument argsAt targets last).1, by rw [targets]; rfl⟩
  | write _ _ _ move dest ref kept =>
    refine ⟨kept.trans ?_, ref⟩
    cases move with
    | write _ _ put =>
      rw [dest] at put
      simp only [Store.put, Place.binding, Option.some.injEq] at put
      rw [← put]
      exact Store.root?_setRoot_same _ _ _
  | install running choice step member saved last ref =>
    have reach := run.started (Nat.le_of_succ_le le)
    exact ⟨(orderedArgument (ms := ms) running choice step reach member saved last).2.2, ref⟩
  | keep _ same ih =>
    have h := ih (Nat.le_of_succ_le le)
    exact ⟨same.trans h.1, h.2⟩

#print axioms HolderHistory.lookup

namespace HolderHistory

variable {x : String} {act : ActId} {v : Held}

theorem waiting {T : Type} [DecidableEq T] {limits : StoreEdits.Limits} {tc : TypeCells T}
    {val : Valuation} {rt rt' : Root → Option T} {body : Body T} {a : AState T}
    {L L' : List Place} (history : HolderHistory code env ms x j act v)
    (carry : WaitingKept.Carries limits tc val rt rt' (ms j).store (ms (j+1)).store
      (ms j).trace (ms (j+1)).trace body act a L L')
    (ref : ReferenceNames.MayHoldRef body x) : HolderHistory code env ms x (j+1) act v :=
  history.keep (carry.same (carry.ref_dead ref))

theorem retire {other : ActId} (history : HolderHistory code env ms x j act v)
    (different : act ≠ other) (drop : (ms (j+1)).store = (ms j).store.dropActivation other) :
    HolderHistory code env ms x (j+1) act v := by
  apply history.keep
  rw [drop]
  exact FrameStep.root?_drop_other _ _ fun _ eq => different (Root.binding.inj eq).1

theorem localStep (history : HolderHistory code env ms x j act v)
    (same : PlaceAgrees (ms j).store (ms (j+1)).store (Place.binding act x)) :
    HolderHistory code env ms x (j+1) act v :=
  history.keep (same.2 _ (ov_covers_refl _)).symm

theorem ordered {fs : List (Frame SourcePt)} (history : HolderHistory code env ms x j act v)
    (reach : Reaches code env (Machine.start code) (ms j))
    (live : act ∈ (ms j).store.acts)
    (running : Launch.Running code env (ms j) st g fs (ms j).store [] (.overlap es cs q))
    (choice : env.overlap g.origin ((ms j).counts g.origin).sites = false)
    (step : stepBy code env (ms j) st.id = some (ms (j+1))) :
    HolderHistory code env ms x (j+1) act v := by
  have ok := Launch.reachedValid reach
  apply history.localStep
  apply (Launch.orderedLaunch ok running choice step).1.agrees
  intro index _ name
  exact Launch.Running.apart ok running (r := .binding act x)
    (by simp [Store.rootExists, live]) (Nat.le_add_right _ index) name

end HolderHistory

#print axioms HolderHistory.waiting
#print axioms HolderHistory.retire
#print axioms HolderHistory.ordered

/-- Construct the copy edge at the instant the ordered member is installed.
The index counts emitted records, including those of preceding frames. -/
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
  exact .ordered running choice step (Nat.lt_succ_self j) member rfl saved last read source
    installed born (by omega) born

#print axioms Copies.installOrdered

variable {R : Reader} {w : Witness R} {src : SourceProgram}

def Provenance (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (j : Nat) (st : Strand SourcePt)
    (g : Frame SourcePt) (x : String) (v : Held) (root : Root) (i : Nat) (ts : List Place) : Prop :=
  ∃ n r bound first state, ReadAt code env ms j st g x v n r ∧
    Copies code env ms root x v ts i bound n r ∧
    BindingSource w src code env ms bound root v ts i first state

structure Origin (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (j : Nat) (st : Strand SourcePt)
    (g : Frame SourcePt) (x : String) (v : Held) (c : Ctx R.BodyTy) (a : AState R.BodyTy)
    (place : RPlace R.BodyTy) (root : Root) (i : Nat) (ts : List Place) : Prop where
  holder : holderOf c place = some x
  checked : placeRejection c a place = none
  live : (ms j).store.rootExists root = true
  targets : v.targets = some ts
  history : ∀ h, a.holders.find? (·.name == x) = some h →
    ∀ n r, ReadAt code env ms j st g x v n r → ∃ bound,
      Copies code env ms root x v ts i bound n r ∧
      Trail w src code env ms j root ts v i bound h (ms j).trace a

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
  obtain ⟨h, mem, found, ok⟩ := checkedHolder c a place x origin.holder origin.checked
  obtain ⟨args, suffix⟩ := savedSuffix L
  rw [saved, ← List.append_assoc] at suffix
  obtain ⟨bound,chain,path⟩ := origin.history h found n r read
  obtain ⟨selected, first, state, formation⟩ := path.selection ok mem
  exact ⟨⟨n,r,bound,first,state,read,chain,formation⟩,
    preservedSelection L origin.live selected,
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

#print axioms Copies.useAtCut
#print axioms ReadAt.lookup
#print axioms Preparation.lookup
#print axioms savedSuffix
#print axioms savedSelection

end Kernel.MemberEntry

namespace Kernel.MemberEntry

/-- A preparation reads the holder itself. Its target need not be usable. -/
def holderRead (r : StrandReach) (home : String → ActId) (x : String) : Access :=
  { kind := .read, place := (Place.binding (home x) x).redirectBy r.redirect }

/-- Evidence at entry, before the first attempt. -/
structure PreparedReads (r : StrandReach) (s : Store) (home : String → ActId)
    (names : List String) (value : String → Held) : Prop where
  allowed : ∀ x ∈ names, (holderRead r home x).defined s r.holding = true
  lookup : ∀ x ∈ names, s.get? (holderRead r home x).place = some (value x)
  reference : ∀ x ∈ names, (value x).targets.isSome = true

variable {r : StrandReach} {s : Store} {home : String → ActId} {names : List String}
  {value : String → Held}

/-- On an ordered strand only the holder needs to be present.
No assumption about the validity of its target enters the permission. -/
theorem PreparedReads.ofBindings (straight : r.redirect = [])
    (live : ∀ x ∈ names, home x ∈ s.acts)
    (bound : ∀ x ∈ names, s.root? (.binding (home x) x) = some (value x))
    (refs : ∀ x ∈ names, (value x).targets.isSome = true) :
    PreparedReads r s home names value := by
  have get : ∀ x ∈ names, s.get? (holderRead r home x).place = some (value x) := by
    intro x hx
    rw [holderRead, straight]
    exact bound x hx
  refine ⟨?_, get, refs⟩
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

/-- At any cut of the ordered prefix, including the first preparation,
use the actual strand and the stack frame that holds each name. The
home frame can differ from both the top and the referent's owner. -/
theorem PreparedReads.atRun {b : Started SiteCode} {env : Env}
    {ms : Nat → Machine SourcePt} {i last : Nat} {id : StrandId}
    {st : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    (run : RunTo b env ms last) (cut : i ≤ last) (ordered : NoneTaken (ms last))
    (get : (ms i).strand? id = some st) (top : st.frames = f :: fs)
    (straight : Reaches b env (Machine.start b) (ms i) → NoneTaken (ms i) →
      ∀ strand ∈ (ms i).strands, strand.reach.redirect = [])
    (homes : ∀ x ∈ names, ∃ g ∈ f :: fs, g.act = homeIn f.point.inside f.act x)
    (bound : ∀ x ∈ names,
      (ms i).store.root? (.binding (homeIn f.point.inside f.act x) x) = some (value x))
    (refs : ∀ x ∈ names, (value x).targets.isSome = true) :
    st.reach.redirect = [] ∧
      PreparedReads st.reach (ms i).store (homeIn f.point.inside f.act) names value := by
  have reach := run.started cut
  have here := ordered.before reach (run.reaches cut (Nat.le_refl last))
  have mem : st ∈ (ms i).strands := List.mem_of_find?_eq_some get
  have plain := straight reach here st mem
  refine ⟨plain, PreparedReads.ofBindings plain ?_ bound refs⟩
  intro x hx
  obtain ⟨g, frame, eq⟩ := homes x hx
  rw [← eq]
  apply (FrameReach.struct_reaches reach).alive st mem
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨FrameReach.key g,
    List.mem_map.mpr ⟨g, by rw [top]; exact frame, rfl⟩, rfl⟩

#print axioms PreparedReads.atRun

/-- The source lookup must name this home's image. Recover the
physical value, including range base and selectors, before the row runs. -/
theorem PreparedReads.atSource {b : Started SiteCode} {env : Env}
    {ms : Nat → Machine SourcePt} {n : Nat} {id : StrandId}
    {st : Strand SourcePt} {f : Frame SourcePt}
    (run : RunTo b env ms n) (frame : OrderedFrame b env (ms n) id st f)
    (straight : Reaches b env (Machine.start b) (ms n) → NoneTaken (ms n) →
      ∀ strand ∈ (ms n).strands, strand.reach.redirect = [])
    (homes : ∀ x ∈ names, ∃ g ∈ st.frames, g.act = homeIn f.point.inside f.act x)
    (mapped : ∀ x ∈ names, viewNames (ms n).running
      (.binding (homeIn f.point.inside f.act x) x) = .binding f.readAct x)
    (bound : ∀ x ∈ names, ∃ v, (ms n).asSource.store.root? (.binding f.readAct x) = some v ∧
      v.targets.isSome = true) :
    ∃ values, PreparedReads st.reach (ms n).store (homeIn f.point.inside f.act) names values ∧
      ∀ x ∈ names, (ms n).asSource.store.root? (.binding f.readAct x) =
        some ((values x).renamed (viewNames (ms n).running)) := by
  let root := fun x => Root.binding (homeIn f.point.inside f.act x) x
  let values := fun x => ((ms n).store.root? (root x)).getD (.ref (Place.binding f.act x))
  have actual : ∀ x ∈ names, (ms n).store.root? (root x) = some (values x) ∧
      (values x).targets.isSome = true ∧
      (ms n).asSource.store.root? (.binding f.readAct x) =
        some ((values x).renamed (viewNames (ms n).running)) := by
    intro x hx
    have eq : (ms n).asSource.store.root? (.binding f.readAct x) =
        ((ms n).store.root? (root x)).map (Held.renamed (viewNames (ms n).running)) := by
      rw [← mapped x hx]
      exact Store.root?_renamed (viewNames_injective _) _ _
    obtain ⟨v, hit, ref⟩ := bound x hx
    rw [eq] at hit
    obtain ⟨w, get, same⟩ := Option.map_eq_some_iff.mp hit
    have val : values x = w := by simp [values, get]
    rw [val, eq, get]
    refine ⟨rfl, ?_, rfl⟩
    rw [← same] at ref
    cases w <;> exact ref
  obtain ⟨fs, top⟩ := frame.1.2.2.2.2.2
  have checked := PreparedReads.atRun (names := names) (value := values)
    run (Nat.le_refl n) frame.2 frame.1.2.2.1 top straight
    (by rw [← top]; exact homes) (fun x hx => (actual x hx).1)
    (fun x hx => (actual x hx).2.1)
  exact ⟨values, checked.2, fun x hx => (actual x hx).2.2⟩

#print axioms PreparedReads.atSource

/-- Recover the inputs of a later site after removing the member. A
skipped name must already have an outer value. Names outside the
hand-back list retain their old lookup. -/
theorem PreparedReads.afterReturn {w : MemberAt} {own a : ActId}
    {inside : Option MemberAt} {outerNames' : List String}
    {before written : Store} {reach : StrandReach} {events : List RowEvent}
    (plain : reach.redirect = [])
    (ran : execRow reach (w.handBack own) before [] = .ok written events (.ret []))
    (outer : w.outer = outerNames inside a outerNames')
    (scope : ∀ x ∈ names, x ∈ outerNames')
    (straight : r.redirect = [])
    (live : ∀ x ∈ names, homeIn inside a x ∈ s.acts)
    (outside : ∀ x ∈ names, homeIn inside a x ≠ own)
    (kept : ∀ x ∈ names, s.root? (.binding (homeIn inside a x) x) =
      (written.dropActivation own).root? (.binding (homeIn inside a x) x))
    (source : ∀ x ∈ names,
      let old := before.root? (.binding (homeIn inside a x) x)
      if x ∈ w.bound.filter (fun n => (Place.binding own n).outsideCopies) then
        ∀ v, before.root? (.binding own x) = some v →
          (if DescribeProof.Loop.departing own v then old else some v) = some (value x)
      else old = some (value x))
    (refs : ∀ x ∈ names, (value x).targets.isSome = true) :
    PreparedReads r s (homeIn inside a) names value := by
  apply PreparedReads.ofBindings straight live _ refs
  intro x hx
  rw [kept x hx, FrameStep.root?_drop_other _ _ (fun _ eq => outside x hx (Root.binding.inj eq).1)]
  have input := source x hx
  by_cases sent : x ∈ w.bound.filter (fun n => (Place.binding own n).outsideCopies)
  · obtain ⟨v, get, result⟩ :=
      DescribeProof.Loop.handBack_lookup plain ran outer (scope x hx) sent
    rw [result]
    simp only [if_pos sent] at input
    exact input v get
  · rw [((DescribeProof.Loop.handBack plain ran).2.keeps _ (by
      intro y hy eq
      exact sent ((Root.binding.inj eq).2.symm ▸ hy)))]
    simpa only [if_neg sent] using input

#print axioms PreparedReads.afterReturn

/-- A missing binding cannot provide preparation evidence, even at a
later index whose predecessors have already been read. -/
theorem PreparedReads.missing {x : String} (mem : x ∈ names)
    (absent : s.get? (holderRead r home x).place = none) :
    ¬ PreparedReads r s home names value := by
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
    exact ⟨fun y hy => h.allowed y (List.mem_cons_of_mem _ hy),
      fun y hy => h.lookup y (List.mem_cons_of_mem _ hy),
      fun y hy => h.reference y (List.mem_cons_of_mem _ hy)⟩

/-- All cuts use the entry store, including a cut after repeated reads. -/
theorem PreparedReads.starts (h : PreparedReads r s home names value)
    (next : List (String × Held) → SourcePt) {row : Row SourcePt} {u : Store} {acc : List RowEvent}
    (path : RowPrefix r (readRefs home names [] fun xs => .finish (.goto (next xs))) s row u acc) :
    row.StartsDefined r u := by
  exact (h.prepared next []).starts path

/-- The continuation receives exactly the values read, in source order. -/
theorem PreparedReads.run (h : PreparedReads r s home names value)
    (next : List (String × Held) → SourcePt) (seen : List (String × Held)) (before : List RowEvent) :
    execRow r (readRefs home names seen fun xs => .finish (.goto (next xs))) s before =
      .ok s (before ++ names.map (fun x => RowEvent.access (holderRead r home x) none))
        (.goto (next (seen ++ names.map (fun x => (x, value x))))) := by
  induction names generalizing seen before with
  | nil => simp [readRefs, execRow]
  | cons x xs ih =>
    have hx : x ∈ x :: xs := List.mem_cons_self ..
    have tail : PreparedReads r s home xs value :=
      ⟨fun y hy => h.allowed y (List.mem_cons_of_mem _ hy),
       fun y hy => h.lookup y (List.mem_cons_of_mem _ hy),
       fun y hy => h.reference y (List.mem_cons_of_mem _ hy)⟩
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
#print axioms PreparedReads.ofBindings
#print axioms PreparedReads.starts
#print axioms PreparedReads.run
#print axioms PreparedReads.not_stuck

/-- Recover the spelling and the declaration root from the very site
selected at this cut, without using a completed preparation. -/
def PreparationName (c : SiteCode) (pt : SourcePt) (x : String) : Prop :=
  ∃ site fn p rest spelling, c.siteAt pt = some site ∧ site.form = .run ∧
    c.base.source.fn? site.fn = some fn ∧ site.positions = p :: rest ∧
    (scopeAt fn p).lookup spelling = some x ∧
    isReference fn ((fnPositions fn).length + 1) x = true

theorem preparationName_of {c : SiteCode} {pt : SourcePt} {x : String}
    (selected : c.preparationNames pt = some names) (listed : x ∈ names) :
    PreparationName c pt x := by
  cases atSite : c.siteAt pt with
  | none => simp [SiteCode.preparationNames, atSite] at selected
  | some site =>
    cases found : c.base.source.fn? site.fn with
    | none => simp [SiteCode.preparationNames, atSite, found] at selected
    | some fn =>
      cases form : site.form <;> cases ready : site.ready fn pt <;>
        simp [SiteCode.preparationNames, atSite, found, form, ready] at selected
      subst names
      obtain ⟨p, rest, spelling, ps, scope, ref⟩ := SourceCopies.usedRefs_scope listed
      exact ⟨site, fn, p, rest, spelling, atSite, form, found, ps, scope, ref⟩

#print axioms preparationName_of

theorem HolderHistory.project {b : Started SiteCode} {env : Env}
    {ms : Nat → Machine SourcePt} {n : Nat} {act base : ActId} {x : String} {v : Held}
    (history : HolderHistory b env ms x n act v) (run : RunTo b env ms n)
    (mapped : viewNames (ms n).running (.binding act x) = .binding base x) :
    ∃ w, (ms n).asSource.store.root? (.binding base x) = some w ∧ w.targets.isSome = true := by
  obtain ⟨get, ref⟩ := history.lookup run (Nat.le_refl n)
  refine ⟨v.renamed (viewNames (ms n).running), ?_, ?_⟩
  · rw [← mapped]
    exact (Store.root?_renamed (viewNames_injective (ms n).running) (ms n).store
      (.binding act x)).trans (congrArg (Option.map (Held.renamed _)) get)
  · cases v <;> exact ref

#print axioms HolderHistory.project

/-- Index the physical execution ending immediately before this attempt.
No sequential ownership edge is required of an earlier physical launch. -/
theorem preparationsOfPrefixes {R : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} (w : Witness R)
    (roles : ∀ m s st f fn j c a node,
      OrderedFrame (R.started src start received) env m s st f →
      w.nodeOf f.point = some (fn, j) →
      nodeAt? (R.cells src) (R.bodies src) (R.answers src) fn j = some (c, a, node) →
      c.body.matchesPreparation ((R.code src).preparationNames f.point) node.evs = true)
    (straight : ∀ m, Reaches (R.started src start received) env
      (Machine.start (R.started src start received)) m → NoneTaken m →
      ∀ strand ∈ m.strands, strand.reach.redirect = [])
    (inputs : ∀ ms n s st f names,
      RunTo (R.started src start received) env ms n →
      OrderedFrame (R.started src start received) env (ms n) s st f →
      (R.code src).preparationNames f.point = some names →
      ∀ x ∈ names, PreparationName (R.code src) f.point x →
        (∃ g ∈ st.frames, g.act = homeIn f.point.inside f.act x) ∧
        viewNames (ms n).running (.binding (homeIn f.point.inside f.act x) x) = .binding f.readAct x ∧
        ∃ v, HolderHistory (R.started src start received) env ms x n
          (homeIn f.point.inside f.act x) v) :
    PreparationRows (w.realized src env start received) := by
  intro m s st f fn j c a node frame selected found
  have role := roles m s st f fn j c a node frame selected found
  cases prep : (R.code src).preparationNames f.point with
  | none =>
    rw [prep] at role
    exact .inl fun _ mem => Body.ordinary_event role mem
  | some names =>
    obtain ⟨prior, execution⟩ := ReadyArrivalsProof.execution_of_reaches frame.1.1
    obtain ⟨ms, run, eq, _⟩ := PrefixInduction.indexed execution
    subst m
    have atName := fun x (hx : x ∈ names) =>
      inputs ms prior.length s st f names run frame prep x hx (preparationName_of prep hx)
    obtain ⟨_, reads, _⟩ := PreparedReads.atSource (names := names) run frame (straight _)
      (fun x hx => (atName x hx).1) (fun x hx => (atName x hx).2.1)
      (fun x hx => by
        obtain ⟨_, mapped, v, history⟩ := atName x hx
        exact history.project run mapped)
    right
    change Row.Prepared st.reach (ms prior.length).store (Code.rowAt (R.code src) f.point f.act)
    rw [DescribeProof.preparation_row prep]
    exact reads.prepared _ []

#print axioms preparationsOfPrefixes

end Kernel.MemberEntry
