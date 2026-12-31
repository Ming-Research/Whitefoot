module

public import Whitefoot.ReferenceExits

/-! # Lifetimes of returned references

In a run whose assignments only form references into the root context,
copying such a reference cannot introduce an activation of a member.
Check all places of a held value, including its base and selectors.
-/

@[expose] public section


namespace Kernel.ReferenceRoots

def External (h : Held) : Prop :=
  ∀ p ∈ h.places, ∀ a r, p.root = .binding a r → a.1 = []

/-- The binding whose value an expression copies, where it is a bare name and
no measure. -/
def aliased (prm : RowParams) (src : Source) (scope : List (String × String)) (e : Tree) : Option String :=
  match e.kids with
  | [.node "atom" [.node "place" [.node "pbase" [.leaf x]]]] =>
    if (measured? prm src (.node "place" [.node "pbase" [.leaf x]])).isNone then scope.lookup x.text else none
  | _ => none

/-- The names some member hands back. -/
def written (code : SiteCode) : List String :=
  code.sites.flatMap fun s => (code.base.source.fn? s.fn).toList.flatMap fun fn =>
    s.solo.flatMap fun member => (FnReads.of code.base.params code.base.source fn).outputs member

/-- Each binding given a value by copying another, with the binding copied. -/
def feeds (code : SiteCode) : List (String × String) :=
  code.base.source.fns.flatMap fun fn => (bodyPositions fn.body).filterMap fun p =>
    (posInfo fn p).bind fun pi => (sourceBindingAt fn p).bind fun b => b.value.bind fun e =>
      (aliased code.base.params code.base.source pi.scope e).map (b.name, ·)

/-- Add the names that those listed are copied from, `fuel` times. -/
def carriedFrom (pairs : List (String × String)) : Nat → List String → List String
  | 0, names => names
  | fuel + 1, names => carriedFrom pairs fuel
      (names ++ pairs.filterMap fun (to, source) =>
        if names.contains to && !names.contains source then some source else none)

/-- The names handed back and those whose values they may copy. -/
def carried (code : SiteCode) : List String :=
  carriedFrom (feeds code) (feeds code).length (written code)

theorem carriedFrom.keeps {pairs : List (String × String)} {fuel : Nat} {names : List String} {r : String}
    (mem : r ∈ names) : r ∈ carriedFrom pairs fuel names := by
  induction fuel generalizing names with
  | zero => exact mem
  | succ fuel ih => exact ih (List.mem_append_left _ mem)

/-- A binding whose value may be handed back, directly or through copies. -/
def Output (code : SiteCode) (r : String) : Prop := r ∈ carried code

theorem Output.of_member {code : SiteCode} {s : SourceSite} {fn : SourceFn} {member : SoloMember} {r : String}
    (site : s ∈ code.sites) (found : code.base.source.fn? s.fn = some fn) (child : member ∈ s.solo)
    (out : r ∈ (FnReads.of code.base.params code.base.source fn).outputs member) : Output code r :=
  carriedFrom.keeps (List.mem_flatMap.mpr ⟨s, site, List.mem_flatMap.mpr
    ⟨fn, by rw [found]; exact List.mem_singleton.mpr rfl, List.mem_flatMap.mpr ⟨member, child, out⟩⟩⟩)

def Stored (code : SiteCode) (s : Store) : Prop :=
  ∀ a r, Output code r → ∀ h, s.root? (.binding a r) = some h → External h

def PassedOut (code : SiteCode) (args : List (String × Held)) : Prop :=
  ∀ x ∈ args, Output code x.1 → External x.2

variable {code : SiteCode} {s t : Store} {root : Root} {value : Option Held}
  {args : List (String × Held)} {c : Started SiteCode} {env : Env}

theorem External.owned (v : Owned) : External (.owned v) := by
  simp [External, Held.places, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors]

theorem Stored.start (c : Started SiteCode) :
    Stored c.code (Machine.start c : Machine SourcePt).store := by
  intro a r _ h lookup p hp b x eq
  obtain ⟨_, _, _, admits⟩ := Machine.start_selects (EntryStart.mem_of_lookup lookup) hp
  rw [(EntryStart.admits_binding admits eq).1]

theorem Stored.set (before : Stored code s)
    (give : ∀ a r, root = .binding a r → Output code r → ∀ h, value = some h → External h) :
    Stored code (s.setRoot root value) := by
  intro a r out h lookup
  by_cases same : Root.binding a r = root
  · rw [same, Store.root?_setRoot_self] at lookup
    exact give a r same.symm out h lookup
  · rw [Store.root?_setRoot_other _ _ same] at lookup
    exact before a r out h lookup

theorem Stored.put {p : Place} (before : Stored code s) (write : s.put p value = some t)
    (give : p.path = [] → ∀ a r, p.root = .binding a r → Output code r →
      ∀ h, value = some h → External h) : Stored code t := by
  simp only [Store.put] at write
  split at write
  · rename_i empty
    cases write
    exact before.set (give empty)
  · split at write
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp write
      exact before.set (by rintro _ _ _ _ _ eq; cases eq; exact External.owned _)
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp write
      exact before.set (by rintro _ _ _ _ _ eq; cases eq; exact External.owned _)
    · cases write

theorem Stored.drop (before : Stored code s) (a : ActId) :
    Stored code (s.dropActivation a) :=
  fun b r out h lookup => before b r out h (Store.root?_of_dropActivation lookup)

theorem Stored.bind (before : Stored code s) (a : ActId) (passed : PassedOut code args) :
    Stored code (bindArgs s a args) := by
  suffices ∀ u : Store, Stored code u →
      Stored code (args.foldl (fun z nv => z.setRoot (.binding a nv.1) (some nv.2)) u) from
    this (s.beginActivation a) before
  induction args with
  | nil => exact fun _ h => h
  | cons nv rest ih =>
    intro u hu
    apply ih (fun x hx => passed x (List.mem_cons_of_mem _ hx))
      (u.setRoot (.binding a nv.1) (some nv.2))
    apply hu.set
    intro b r eq out h same
    cases eq
    cases same
    exact passed nv List.mem_cons_self out

theorem Stored.handBack {v : MemberAt} {own : ActId} {reach : StrandReach}
    {acc evs : List RowEvent} {ctl : Control SourcePt}
    (before : Stored code s)
    (direct : v.Direct own reach (v.bound.filter fun r => (Place.binding own r).outsideCopies))
    (row : execRow reach (v.handBack own) s acc = .ok t evs ctl) :
    Stored code t := by
  intro a r out h lookup
  rw [(MemberAt.handBack_lookup direct row a r).2] at lookup
  split at lookup
  · exact before own r out h lookup
  · exact before a r out h lookup

/-- The captured values remain external even when the starter waits
between reading them and launching the group. -/
theorem Stored.prepare {reach : StrandReach} (before : Stored code s)
    (empty : reach.redirect = []) (home : String → ActId)
    (q : List (String × Held) → SourcePt) (names : List String)
    {acc evs : List RowEvent} {ctl : Control SourcePt}
    (prior : PassedOut code args)
    (row : execRow reach (readRefs home names args fun refs => .finish (.goto (q refs))) s acc =
      .ok t evs ctl) :
    t = s ∧ ∃ refs, ctl = .goto (q refs) ∧ PassedOut code refs := by
  induction names generalizing args acc with
  | nil =>
    simp only [readRefs, execRow] at row
    cases row
    exact ⟨rfl, args, rfl, prior⟩
  | cons name rest ih =>
    rw [readRefs] at row
    have direct : (Place.binding (home name) name).redirectBy reach.redirect =
        Place.binding (home name) name := by rw [empty]; rfl
    obtain ⟨_, h, lookup, restRow⟩ := Varied.of_read direct row
    refine ih (args := args ++ [(name, h)]) ?_ restRow
    intro x mem out
    rcases List.mem_append.mp mem with earlier | last
    · exact prior x earlier out
    · cases List.mem_singleton.mp last
      exact before (home name) name out h lookup

theorem safeReturns (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (stores : ∀ {m L}, Followed c env m L → m.ended = none → Stored c.code m.store) :
    ReferenceRun.SafeReturns c env := by
  intro m n L t f fs store evs ctl v d past run _ _ _ _ _ due r mem h lookup p hp x eq
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  obtain ⟨_, _, site, member, _, child, index, _, fn, found, names, _⟩ :=
    ReferenceDelivery.Routed.reached ok tested past run.live t
      (List.mem_of_find?_eq_some run.lookup) f facing d due
  have out : Output c.code r := .of_member member found (List.mem_of_getElem? index) (names ▸ mem)
  have root := stores past run.live f.act r out h lookup p hp f.act x eq
  have free := past.freeActivation (a := f.act) (.inl root)
  rw [free] at due
  cases due

#print axioms Stored.start
#print axioms Stored.put
#print axioms Stored.drop
#print axioms Stored.bind
#print axioms Stored.handBack
#print axioms Stored.prepare
#print axioms safeReturns

end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

/-- The machine adds private bindings for operands before the references
read by preparation. These names must be disjoint from the carried ones. -/
def sourceNames (code : SiteCode) : Bool :=
  (carried code).all fun r => r.toList.head? != some '%'

variable {code : SiteCode} {args : List (String × Held)}

theorem sourceNames.privateArg (checked : sourceNames code = true) (x : String) :
    ¬ Output code ("%arg." ++ x) := by
  intro out
  have first := List.all_eq_true.mp checked _ out
  rw [String.toList_append] at first
  cases first

theorem PassedOut.member {site : SourceSite} {fn : SourceFn} {inside : Option MemberAt}
    {act : ActId} {p : SPos} {e : SourcePt × Launch.Args}
    (checked : sourceNames code = true) (passed : PassedOut code args)
    (made : siteMember code.base.params code.base.source site fn inside act args p = .ok e) :
    PassedOut code e.2 := by
  unfold siteMember at made
  split at made
  · cases made
  · split at made
    · cases made
    · split at made
      · cases made
      · split at made <;> cases made
        all_goals
          intro x mem out
          rcases List.mem_append.mp mem with operand | ref
          · obtain ⟨a, _, eq⟩ := List.mem_map.mp operand
            subst x
            exact (sourceNames.privateArg checked _ out).elim
          · exact passed x ref out

theorem PassedOut.entries {site : SourceSite} {fn : SourceFn} {pt : SourcePt} {act : ActId}
    {es : Launch.Entries SourcePt} (checked : sourceNames code = true)
    (passed : PassedOut code pt.refs) (form : site.form = .run)
    (made : site.positions.mapM
      (siteMember code.base.params code.base.source site fn pt.inside act pt.refs) = .ok es) :
    ∀ e ∈ es, PassedOut code e.2 := by
  intro e mem
  obtain ⟨j, entry⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_, _, created⟩ := (ReferenceChecks.runEntries (c := code) (pt := pt) form made).2 j e entry
  exact passed.member checked created

#print axioms PassedOut.entries

end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

variable {code : SiteCode} {m n : Machine SourcePt} {es : Launch.Entries SourcePt}
  {c : Started SiteCode} {env : Env} {L : Ledger} {t : Strand SourcePt}
  {f : Frame SourcePt} {fs : List (Frame SourcePt)} {store : Store}
  {evs : List RowEvent} {cells : List Cell} {q : SourcePt}

/-- Split on the actual allocated index, so an older binding need
not be disjoint from any of the places selected by the arguments. -/
theorem Stored.installed {o : StrandId} {taken : Bool}
    (before : Stored code store) (passed : ∀ e ∈ es, PassedOut code e.2)
    (installed : Launch.Installed m n o taken es [] store) :
    Stored code n.store := by
  intro a r out h lookup
  by_cases fresh : ∃ j, j < es.length ∧ a = (o ++ [(m.counts o).started + j], 0)
  · obtain ⟨j, lt, rfl⟩ := fresh
    have entry : es[j]? = some es[j] := List.getElem?_eq_getElem lt
    rw [installed.argsAll j _ entry r (by simp)] at lookup
    have empty : Stored code {} := by
      intro _ _ _ _ absent
      cases absent
    exact empty.bind _ (passed _ (List.mem_of_getElem? entry)) _ r out h lookup
  · have keep := installed.agrees (Place.binding a r) (by
      intro j lt name eq
      exact fresh ⟨j, lt, (Root.binding.inj eq).1⟩)
    have same : store.root? (.binding a r) = n.store.root? (.binding a r) :=
      keep.2 _ (ov_covers_refl _)
    exact before a r out h (same.trans lookup)

theorem Stored.launch (ok : ReferenceRun c.code) (names : sourceNames c.code = true)
    (past : Followed c env m L) (before : Stored c.code m.store)
    (passed : PassedOut c.code f.point.refs)
    (run : Launch.Running c env m t f fs store evs (.overlap es cells q))
    (step : stepBy c env m t.id = some n) : Stored c.code n.store := by
  obtain ⟨s, here, ⟨fn, _, made⟩, accum, row⟩ := SiteCode.launch_row (c := c.code) run.row
  have mem := List.mem_of_find?_eq_some here
  have form := eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.rows s mem)).1
  rw [form] at made
  have inputs := PassedOut.entries (site := s) (fn := fn) (pt := f.point) (act := f.act)
    names passed form made
  have empty : s.cells c.code.base.params c.code.base.source = [] :=
    List.isEmpty_iff.mp (List.all_eq_true.mp ok.direct s mem)
  have noCells : cells = [] := by simp [accum, SourceSite.launchCells, empty]
  have result := run.row
  change execRow t.reach (Code.rowAt c.code f.point f.act) m.store [] = .ok store evs _ at result
  rw [row] at result
  simp only [execRow] at result
  cases result
  have valid := Launch.reachedValid past.reached
  cases choice : env.overlap f.origin (m.counts f.origin).sites with
  | false => exact before.installed inputs (Launch.orderedLaunch valid run choice step).1
  | true =>
    have parent := (Launch.takenExact run choice step).parentAt (List.mem_of_find?_eq_some run.lookup) rfl
    have installed := (Launch.takenLaunch valid run choice step parent rfl).1
    rw [noCells] at installed
    exact before.installed inputs installed

#print axioms Stored.launch

end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

/-- Prepared arguments belong to the frame. Other strands can run
between the read and the launch, even on the same stack. -/
def Prepared (code : SiteCode) (_ : ActId) (p : SourcePt) : Prop :=
  PassedOut code p.refs

namespace Prepared

variable {code : SiteCode} {a : ActId} {p : SourcePt} {c : Started SiteCode}
  {env : Env} {m n : Machine SourcePt} {L : Ledger} {t : Strand SourcePt}
  {f : Frame SourcePt} {fs : List (Frame SourcePt)} {store : Store}
  {evs : List RowEvent} {ctl : Control SourcePt}

theorem plain (role : p.caller = none) : Prepared code a p := by
  simp [Prepared, PassedOut, SourcePt.refs, role]

theorem next (v : MemberAt) (role : p.caller = none) : Prepared code a (v.next p) := by
  unfold MemberAt.next
  rw [role]
  split <;> simp [Prepared, PassedOut, SourcePt.refs]

theorem back (inside : Option MemberAt) (role : p.caller = none) :
    Prepared code a (backTo inside p) := by
  cases inside with
  | none => exact plain role
  | some v => exact next v role

theorem away (ok : ReferenceRun c.code) (before : RunFrame c.code L f.act f.point)
    (run : Launch.Running c env m t f fs store evs ctl)
    (noSite : c.code.siteAt f.point = none) :
    StandingFrames.LeadsAt (Prepared c.code) f (m.counts f.origin) m.store.acts
      (n.members.drop m.members.length) ctl := by
  apply StandingFrames.leadsAt_of_leadsTo
  refine own_execRow_finishes t.reach ?_ run.row
  cases known : c.code.base.source.fn? f.point.fn with
  | none => exact FollowedRefs.unknown_row (c := c.code) known trivial
  | some fn =>
    rw [show Code.rowAt c f.point f.act = c.code.rowAt f.point f.act from rfl]
    rcases before.2.1 noSite with role | ⟨v, role⟩
    · simp only [SiteCode.rowAt, noSite, role]
      have flows := SiteCode.plainFlows (code := c.code) (pt := f.point)
        (a := f.act) (prm := c.code.base.params) rfl ok.rows ok.texts known
      have eq : { f.point with caller := none } = f.point := by rw [← role]
      rw [eq] at flows
      exact flows.mono fun _ h => h.mono (fun _ lead => plain lead.1)
        (fun _ enter _ _ _ => plain enter.1) (fun _ h => h.elim)
    · have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
      have member := (before.1 v inside).1.hasMember ok.rows
      simp only [SiteCode.rowAt, noSite, role, member, ↓reduceIte]
      split
      · exact v.handBack_finishes f.act trivial
      · exact v.row_finishes f.act (fun raw flow =>
          RunFrame.liftControl (v := v) (own := f.act) (ctl := raw)
            (fun _ h => next v h) (fun _ h _ _ _ => plain h) flow)
          (SiteCode.markingFlows (pt := f.point) (a := f.act) ok.rows ok.texts known)

theorem site {s : SourceSite} (ok : ReferenceRun c.code) (names : sourceNames c.code = true)
    (past : Followed c env m L) (before : Stored c.code m.store)
    (prior : Prepared c.code f.act f.point) (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (here : c.code.siteAt f.point = some s) :
    ((∃ q, ctl = .goto q) ∨ ∃ es cells q, ctl = .overlap es cells q) ∧
    Stored c.code n.store ∧ StandingFrames.LeadsAt (Prepared c.code) f (m.counts f.origin)
      m.store.acts (n.members.drop m.members.length) ctl := by
  have form := eq_of_beq (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp ok.rows s (List.mem_of_find?_eq_some here))).1
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  cases found : c.code.base.source.fn? s.fn with
  | none =>
    simp only [SiteCode.rowAt, here, siteRow, found, execRow] at row
    cases row
  | some fn =>
    cases ready : s.ready fn f.point with
    | false =>
      simp only [SiteCode.rowAt, here, siteRow, found, form, ready, Bool.false_eq_true, ↓reduceIte] at row
      let q := fun refs => { f.point with caller := some (.launch none refs f.point.inside) }
      have direct : t.reach.redirect = [] := by
        rw [ReplayPlaces.redirectOf]
        exact SiteCode.noAccumulations.redirects ok.direct past.reached t (List.mem_of_find?_eq_some run.lookup)
      obtain ⟨rfl, refs, rfl, passed⟩ := before.prepare (reach := t.reach) (args := []) direct
        (homeIn f.point.inside f.act) q (usedRefs fn s.positions) (by simp [PassedOut]) row
      refine ⟨.inl ⟨_, rfl⟩, ?_, ?_⟩
      · let moved := { Launch.tick t with frames := { f with point := q refs } :: fs }
        rw [run.result (u := (m.afterRow t.id m.store evs).setStrand moved) step rfl]
        change Stored c.code (m.afterRow t.id m.store evs).store
        rw [Machine.afterRow_store]
        exact before
      · show Prepared c.code f.act (q refs)
        intro x mem out
        simp only [q, SourcePt.refs, List.mem_filter] at mem
        exact passed x mem.1 out
    | true =>
      simp only [SiteCode.rowAt, here, siteRow, found, form, ready, ↓reduceIte] at row
      split at row
      · cases row
      · rename_i members made
        split at row
        · cases row
        · simp only [execRow] at row
          cases row
          refine ⟨.inr ⟨_, _, _, rfl⟩, Stored.launch ok names past before prior run step,
            back _ rfl, ?_⟩
          intro j e entry _ _ _
          obtain ⟨p, _, created⟩ :=
            (ReferenceChecks.runEntries (c := c.code) (pt := f.point) form made).2 j e entry
          obtain ⟨_, _, ⟨_, _, called⟩ | own⟩ := RowReasons.siteMember_entry created
          · rw [called]
            simp [Prepared, PassedOut, SourcePt.refs, SourceSite.entry]
          · rw [own]
            exact next _ rfl

theorem step {src : StepSource} (ok : ReferenceRun c.code) (names : sourceNames c.code = true)
    (past : Followed c env m L) (stored : Stored c.code m.store)
    (before : StandingFrames.On (Prepared c.code) m)
    (move : stepAt c env m src = some n) (live : n.ended = none) :
    StandingFrames.On (Prepared c.code) n := by
  refine (StandingFrames.stepAtFrame (K' := Prepared c.code) past.reached move before
    (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h) ?_).resolve_left (fun bad => bad live)
  intro g frame _ prior id which st lookup out events control row
  subst src
  obtain ⟨key, rest, run⟩ := RefersAsListed.runningRow (c := c) (env := env) (id := id)
    (n := n) move frame lookup row
  subst id
  cases here : c.code.siteAt g.point with
  | none => exact away (n := n) ok (ok.running past run) run here
  | some s => exact (site ok names past stored prior run move here).2.2

#print axioms step
#print axioms away
#print axioms site

end Prepared
end Kernel.ReferenceRoots
