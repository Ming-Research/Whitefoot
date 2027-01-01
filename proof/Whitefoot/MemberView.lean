module

public import Whitefoot.SourceSites
public import Whitefoot.Objects
public import Whitefoot.MemberExchange

/-!
# A machine as the source's statements read it

A member of an overlap site that is not a call runs in an activation of its
own, though its statements are the reaching activation's [PAR-1, PAR-2].
`Machine.asSource` gives the machine as those statements name it, and both the
judgment of sites and the state at an arrival read a machine through the one
map of names it is made of (`MemberAt.home`).

The store is read with the names of the member that runs exchanged with those
of the activation that reached its site (`MemberAt.exchange`), so that each
binding a statement there names is found. The trace follows every member frame,
including the waiting frames that may have made an earlier binding
(`MemberAt.asBase`). The launch puts the value of
each reference variable the member is given into a binding of the member; the
source has no such step, so the record of it stays under the member's name,
where nothing reads it, and what the variable refers to is valid exactly where
the variable the source declares is. Every event keeps its position.
-/

@[expose] public section


namespace Kernel

def WindowExtent.renamed (g : Root → Root) (w : WindowExtent) : WindowExtent :=
  { w with base := w.base.renamed g }

def WindowBoundary.renamed (g : Root → Root) (b : WindowBoundary) : WindowBoundary :=
  { b with holders := b.holders.map g, operands := b.operands.map (Place.renamed g),
           changes := b.changes.map (WindowExtent.renamed g) }

/-- A copied reference may keep its binding name while its targets and
support change names with the other places in the event. -/
def EvKind.renameRoots (g binding : Root → Root) : EvKind → EvKind
  | .access a => .access (a.renamed g)
  | .window b => .window (b.renamed g)
  | .refBind r ts b =>
    .refBind (binding r) (ts.map (Place.renamed g))
      ⟨b.base.map fun x => ⟨x.toPlace.renamed g, x.start⟩, b.selectors.map (Place.renamed g)⟩
  | .scopeEnd rs => .scopeEnd (rs.map g)
  | .hostNow fn args call outcome writes accesses =>
    .hostNow fn args call (outcome.renamed g) (writes.map (Held.renamed g)) (accesses.map (Access.renamed g))
  | .hostProduce call outcome writes => .hostProduce call (outcome.renamed g) (writes.map (Held.renamed g))
  | k => k

def Event.renameRoots (g binding : Root → Root) (e : Event) : Event :=
  { e with kind := e.kind.renameRoots g binding }

def EvKind.renamed (g : Root → Root) : EvKind → EvKind := EvKind.renameRoots g g

def Event.renamed (g : Root → Root) (e : Event) : Event := { e with kind := e.kind.renamed g }

namespace MemberAt

variable (w : MemberAt) (own : ActId)

/-- A root an event names, as the activation that reached the site has it: a
binding of the member, and one the member names that a member around it holds,
is that activation's own. -/
def asBase : Root → Root
  | .binding a n => if a = own ∨ a = w.owner own n ∨ a = w.home own n then .binding w.base n else .binding a n
  | r => r

/-- A launch binding keeps its private root through every change of names.
Its targets and support are places in the same reading as other events. -/
def asBaseEvent (copied : Bool) (e : Event) : Event :=
  e.renameRoots (w.asBase own) (if copied then id else w.asBase own)

end MemberAt

/-- The members among a strand's frames whose statements run now, each with
its activation: of those of one reaching activation the innermost, which the
stack has first. The others wait for it, before their own start or around it. -/
def runningMembers : List (Frame SourcePt) → List (ActId × MemberAt)
  | [] => []
  | f :: rest =>
    match f.point.inside with
    | some w => (f.act, w) :: (runningMembers rest).filter fun x => x.2.base != w.base
    | none => runningMembers rest

/-- The members of a machine whose statements run now. -/
def Machine.running (m : Machine SourcePt) : List (ActId × MemberAt) :=
  m.strands.flatMap fun st => runningMembers st.frames

/-- The names of a store where some members run: each one's exchange, those
of different reaching activations moving different bindings. -/
def viewNames : List (ActId × MemberAt) → Root → Root
  | [] => id
  | (own, w) :: rest => viewNames rest ∘ w.exchange own

/-- The launch binds the arguments of activation zero of each new origin.
Look up the original binding before renaming anything. The member that got
the copy may be waiting below a nested run with the same base. A later
binding by the member itself has its own origin. -/
def Machine.launchBinding (m : Machine SourcePt) (e : Event) : Bool :=
  match e.kind with
  | .refBind (.binding (child, 0) _) _ _ =>
    (m.members.lookup child).any fun key => key.origin == e.origin
  | _ => false

/-- Unlike the store, the trace can name a binding from any enclosing
member, even when the current member received a copy through another one. -/
def Machine.historyMembers (m : Machine SourcePt) : List (ActId × MemberAt) :=
  m.strands.flatMap fun st => st.frames.filterMap fun f =>
    f.point.inside.map fun w => (f.act, w)

/-- Read a root from the innermost frame outwards. -/
def historyNames : List (ActId × MemberAt) → Root → Root
  | [] => id
  | (own, w) :: rest => historyNames rest ∘ w.asBase own

def viewEvent (copied : Bool) (xs : List (ActId × MemberAt)) (e : Event) : Event :=
  match xs with
  | [] => e
  | _ :: _ =>
    let g := historyNames xs
    e.renameRoots g (if copied then id else g)

def Machine.readEvent (m : Machine SourcePt) (xs : List (ActId × MemberAt)) (e : Event) : Event :=
  viewEvent (m.launchBinding e) xs e

/-- A machine as the statements of its frames name it. -/
def Machine.asSource (m : Machine SourcePt) : Machine SourcePt :=
  { m with store := m.store.renamed (viewNames m.running), trace := m.trace.map (m.readEvent m.historyMembers) }

/-- Where no frame is a member's but calls, no member's statements run. -/
theorem Machine.running_plain {m : Machine SourcePt} (plain : ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.point.inside = none) :
    m.running = [] := by
  have frames : ∀ fs : List (Frame SourcePt), (∀ f ∈ fs, f.point.inside = none) → runningMembers fs = [] := by
    intro fs
    induction fs with
    | nil => exact fun _ => rfl
    | cons f fs ih =>
      intro h
      simp only [runningMembers, h f List.mem_cons_self]
      exact ih fun g hg => h g (List.mem_cons_of_mem _ hg)
  exact List.flatMap_eq_nil_iff.mpr fun st hst => frames st.frames (plain st hst)

/-- Where no member runs but calls, a machine is read as it is. -/
theorem Machine.asSource_plain {m : Machine SourcePt} (plain : ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.point.inside = none) :
    m.asSource = m := by
  have none : m.running = [] := Machine.running_plain plain
  have empty : m.historyMembers = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro st hst
    apply List.filterMap_eq_nil_iff.mpr
    intro f hf
    simp only [plain st hst f hf, Option.map_none]
  have same : m.readEvent [] = id := rfl
  simp only [Machine.asSource, none, empty, viewNames, Store.renamed_id, same, Array.map_id]

theorem viewNames_rootMap (xs : List (ActId × MemberAt)) : RootMap (viewNames xs) := by
  induction xs with
  | nil => exact .id
  | cons x xs ih => exact ih.comp (swapOwner_rootMap _ _)

theorem viewNames_injective (xs : List (ActId × MemberAt)) (a b : Root) (h : viewNames xs a = viewNames xs b) :
    a = b := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih => exact swapOwner_injective _ _ (ih _ _ h)

/-! ## A machine whose frames are the source's

`Machine.asSource` leaves the strands as they are. What reads an arrival names
its activation by the running frame and tells one arrival from the next by the
strands, so an execution is read through `Machine.asStatements`: each frame of a
member is one of the activation whose statements it runs. -/

/-- A member as its statements read themselves: they name the activation that
reached the site, whose every binding is its own. -/
def MemberAt.whole (w : MemberAt) : MemberAt := { w with outer := [], given := [], seen := [], bound := [] }

/-- A point of a member as the source's statements have it. -/
def SourcePt.asStatement (names : Root → Root) (pt : SourcePt) : SourcePt :=
  match pt.caller with
  | some (.member w) => { pt with caller := some (.member w.whole) }
  | some (.launch range refs inside) =>
    { pt with caller := some (.launch range (refs.map fun x => (x.1, x.2.renamed names)) (inside.map MemberAt.whole)) }
  | _ => pt

/-- A frame of a member as one of the activation whose statements it runs. -/
def Frame.asStatement (names : Root → Root) (f : Frame SourcePt) : Frame SourcePt :=
  { f with
    point := f.point.asStatement names
    act := (f.point.inside.map (·.base)).getD f.act
    dests := f.dests.map (Place.renamed names) }

/-- Whether a point stands between two statements of the source, where no row
of the source does: at the end of a member that is no call, where the machine
takes a member off its strand; at the edge out of a run; and where the starting
strand goes on after the iterations of a counted loop. -/
def SiteCode.between (c : SiteCode) (pt : SourcePt) : Bool :=
  let after := (pt.phase == runLeavePhase && c.inRun pt.fn pt.pos) ||
    (pt.phase == loopLaunchPhase && c.isLoop pt.fn pt.pos)
  match pt.caller with
  | none => after
  | some (.member _) => pt.phase == memberReturnPhase || after
  | _ => false

/-- Whether a member is an iteration of a counted loop of the code. -/
def SiteCode.iteration (c : SiteCode) (w : MemberAt) : Bool :=
  w.region.getLast? == some 0 && c.isLoop w.fn w.region.dropLast

/-- Whether the row at a point is one of the launch of a run: it begins the
run's members, or reads what they are given. -/
def SiteCode.launchesRun (c : SiteCode) (pt : SourcePt) : Bool := (c.siteAt pt).any fun s => s.form == .run

/-- Whether the row at a point is one of a counted loop that is a site, but for
its body's own: the loop's header, the launch of its iterations, the end of an
iteration, and the point its starting strand goes on at when they have ended. -/
def SiteCode.loopStep (c : SiteCode) (pt : SourcePt) : Bool :=
  (c.siteAt pt).any (fun s => s.form != .run) ||
    ((pt.phase == 2 || pt.phase == loopLaunchPhase) && c.isLoop pt.fn pt.pos) ||
    match pt.caller with
    | some (.member w) => pt.phase == memberReturnPhase && c.iteration w
    | _ => false

/-- A strand as the source's statements have it. One that stands between two of
them waits: it executes no row of the source there. -/
def Strand.asStatements (c : SiteCode) (names : Root → Root) (st : Strand SourcePt) : Strand SourcePt :=
  { st with
    frames := st.frames.map (Frame.asStatement names)
    mode := match st.frames with
      | f :: _ => if c.between f.point then .joining [] [] f.point else st.mode
      | [] => st.mode }

/-- A machine as an execution of the source's statements has it: `asSource`,
with each frame of a member the reaching activation's. A code with no site has
no member. -/
def Machine.asStatements (c : SiteCode) (m : Machine SourcePt) : Machine SourcePt :=
  if c.sites.isEmpty then m
  else { m.asSource with strands := m.strands.map (Strand.asStatements c (viewNames m.running)) }

/-- A frame that is no member's but a call's is the source's own. -/
theorem Frame.asStatement_plain {f : Frame SourcePt} (plain : f.point.inside = none) :
    f.asStatement (viewNames []) = f := by
  have point : f.point.asStatement (viewNames []) = f.point := by
    cases role : f.point.caller with
    | none => simp only [SourcePt.asStatement, role]
    | some k =>
      cases k with
      | call act => simp only [SourcePt.asStatement, role]
      | member w => simp only [SourcePt.inside, role, reduceCtorEq] at plain
      | launch range refs inside =>
        have none_ : inside = none := by simpa only [SourcePt.inside, role] using plain
        subst none_
        have same : refs.map (fun x => (x.1, x.2.renamed (viewNames []))) = refs := by
          refine (List.map_congr_left ?_).trans (List.map_id _)
          intro x _
          change (x.1, x.2.renamed id) = x
          rw [Held.renamed_id]
        simp only [SourcePt.asStatement, role, same, Option.map_none]
        rw [← role]
  have act : (f.point.inside.map (·.base)).getD f.act = f.act := by
    simp only [plain, Option.map_none, Option.getD_none]
  have dests : f.dests.map (Place.renamed (viewNames [])) = f.dests := List.map_id f.dests
  simp only [Frame.asStatement, point, act, dests]

/-- Where no frame is a member's but calls, the store keeps its names. -/
theorem Machine.asStatements_store {c : SiteCode} {m : Machine SourcePt}
    (plain : ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.point.inside = none) : (m.asStatements c).store = m.store := by
  unfold Machine.asStatements
  split
  · rfl
  · show m.asSource.store = m.store
    rw [Machine.asSource_plain plain]

/-- A frame as the source's statements have it reads its own activation, unless
it is that of a member that is a call. -/
theorem Frame.asStatement_reads (names : Root → Root) (f : Frame SourcePt) :
    (f.asStatement names).readAct = (f.asStatement names).act ∨ ∃ a, f.point.caller = some (.call a) := by
  cases role : f.point.caller with
  | none =>
    left
    simp only [Frame.readAct, PointReading.act, Frame.asStatement, SourcePt.asStatement, SourcePt.callAct?,
      SourcePt.inside, role, Option.map_none, Option.getD_none]
  | some k =>
    cases k with
    | call a => exact .inr ⟨a, rfl⟩
    | member w =>
      left
      simp only [Frame.readAct, PointReading.act, Frame.asStatement, SourcePt.asStatement, SourcePt.callAct?,
        SourcePt.inside, MemberAt.whole, role, Option.map_some, Option.getD_some, Option.getD_none]
    | launch range refs inside =>
      left
      cases inside <;>
        simp only [Frame.readAct, PointReading.act, Frame.asStatement, SourcePt.asStatement, SourcePt.callAct?,
          SourcePt.inside, MemberAt.whole, role, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]

/-- The original state pieces are used where every frame is plain or a call
member, outside intermediate points. Even a run of calls may pass through a
`.launch` frame after reading its reference arguments. -/
def Machine.CallsOnly (c : SiteCode) (m : Machine SourcePt) : Prop :=
  ∀ st ∈ m.strands, ∀ f ∈ st.frames,
    (f.point.caller = none ∨ ∃ act, f.point.caller = some (.call act)) ∧ c.between f.point = false

/-- `CallsOnly`, or a frame that has read what a run outside any member is given
and is about to launch it. What is proved of a run of calls holds there too:
the frame still stands at the run's first statement, in its own activation. -/
def Machine.CallsOrLaunch (c : SiteCode) (m : Machine SourcePt) : Prop :=
  ∀ st ∈ m.strands, ∀ f ∈ st.frames,
    (f.point.caller = none ∨ (∃ act, f.point.caller = some (.call act)) ∨
      ∃ refs, f.point.caller = some (.launch none refs none)) ∧ c.between f.point = false

theorem Machine.CallsOnly.orLaunch {c : SiteCode} {m : Machine SourcePt} (h : m.CallsOnly c) : m.CallsOrLaunch c :=
  fun st hst f hf => ⟨(h st hst f hf).1.imp_right .inl, (h st hst f hf).2⟩

/-- Preparing a run outside any member leaves the activation's names unchanged. -/
theorem Machine.asStatements_callsOrLaunch {c : SiteCode} {m : Machine SourcePt} (h : m.CallsOrLaunch c) :
    m.asStatements c = m := by
  have inside : ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.point.inside = none := by
    intro st hst f hf
    rcases (h st hst f hf).1 with plain | ⟨act, call⟩ | ⟨refs, launch⟩
    · simp only [SourcePt.inside, plain]
    · simp only [SourcePt.inside, call]
    · simp only [SourcePt.inside, launch]
  have none_ : m.running = [] := Machine.running_plain inside
  have frame : ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.asStatement (viewNames []) = f :=
    fun st hst f hf => Frame.asStatement_plain (inside st hst f hf)
  have strand : ∀ st ∈ m.strands, st.asStatements c (viewNames []) = st := by
    intro st hst
    have same : st.frames.map (Frame.asStatement (viewNames [])) = st.frames :=
      (List.map_congr_left (frame st hst)).trans (List.map_id _)
    have mode : (match st.frames with
        | f :: _ => if c.between f.point then .joining [] [] f.point else st.mode
        | [] => st.mode) = st.mode := by
      split
      · rename_i f rest eq
        have out : c.between f.point = false := (h st hst f (by rw [eq]; exact List.mem_cons_self)).2
        simp only [out, Bool.false_eq_true, ↓reduceIte]
      · rfl
    simp only [Strand.asStatements, same, mode]
  have strands : m.strands.map (Strand.asStatements c (viewNames [])) = m.strands :=
    (List.map_congr_left strand).trans (List.map_id _)
  unfold Machine.asStatements
  split
  · rfl
  · rw [Machine.asSource_plain inside, none_, strands]

/-- A machine of calls alone is read as it is. -/
theorem Machine.asStatements_callsOnly {c : SiteCode} {m : Machine SourcePt} (h : m.CallsOnly c) :
    m.asStatements c = m :=
  Machine.asStatements_callsOrLaunch h.orLaunch

/-- The strands of a machine keep their identities where the source's
statements read it. -/
theorem Machine.asStatements_ids (c : SiteCode) (m : Machine SourcePt) :
    (m.asStatements c).strands.map (·.id) = m.strands.map (·.id) := by
  unfold Machine.asStatements
  split
  · rfl
  · show (m.strands.map (Strand.asStatements c (viewNames m.running))).map (·.id) = _
    rw [List.map_map]
    rfl

/-- An execution starts outside any member. -/
theorem Machine.start_callsOnly (b : Started SiteCode) : (Machine.start b : Machine SourcePt).CallsOnly b.code := by
  have entry : (Code.entry b.code : SourcePt).caller = none ∧ (Code.entry b.code : SourcePt).phase = 0 := by
    show b.code.base.source.entryPt.caller = none ∧ b.code.base.source.entryPt.phase = 0
    unfold Source.entryPt
    split
    · unfold entryOf entryWith
      split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  intro st hst f hf
  obtain rfl := List.mem_singleton.mp hst
  obtain rfl := List.mem_singleton.mp hf
  refine ⟨.inl entry.1, ?_⟩
  show b.code.between (Code.entry b.code) = false
  simp only [SiteCode.between, entry.1, entry.2]
  rfl

end Kernel
