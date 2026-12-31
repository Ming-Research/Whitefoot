module

public import Whitefoot.ReferenceWrites

/-! # Ordinary outer frames

A single result can be returned immediately or saved across the release
of the local bindings. The saved result is private to the return row.
The row that takes it back can only remove it or read it. -/

@[expose] public section


namespace Kernel.ReferenceRoots

def outerGo (ctl : Control SourcePt) : Prop :=
  ReferenceControls.localGo ctl ∨ (∃ q : SourcePt, ∃ ends rel,
    ctl = .scopeExit ends rel q ∧ q.phase = 4) ∨ ∃ results, ctl = .ret results

def OuterRow (code : SiteCode) (a : ActId) (row : Row SourcePt) : Prop :=
  Keeps code none a row ∧ RowFinishes outerGo row

namespace OuterRow

variable {code : SiteCode} {a : ActId} {prm : RowParams} {src : Source}
  {fn : SourceFn} {pt : SourcePt} {pi : PosInfo} {e : Tree}

theorem outside (why : String) : OuterRow code a (.outside why) :=
  ⟨Keeps.outside _, .outside _⟩

theorem ret (vs : List Owned) : OuterRow code a (.finish (.ret vs)) :=
  ⟨Keeps.finish _, .finish _ (.inr (.inr ⟨_, rfl⟩))⟩

theorem release {ends : List String} {rel : List (Place × (Owned → List ObjId))}
    {q : SourcePt} (phase : q.phase = 4) : OuterRow code a (.finish (.scopeExit ends rel q)) :=
  ⟨Keeps.finish _, .finish _ (.inr (.inl ⟨_, _, _, rfl, phase⟩))⟩

theorem save {name : String} {h : Held} {row : Row SourcePt}
    (absent : outsideOutputs code name = true) (rest : OuterRow code a row) :
    OuterRow code a (.write (.binding a name) h row) :=
  ⟨Keeps.write (fun out => (outsideOutputs.absent absent out).elim) rest.1, .write _ _ _ rest.2⟩

theorem eval {scope : List (String × String)} {fuel : Nat} {k : Held → Row SourcePt}
    (checked : noExchange prm src e = true) (rest : ∀ h, OuterRow code a (k h)) :
    OuterRow code a (withExpr prm src a scope fuel e k) :=
  ⟨Keeps.expression checked (fun h => (rest h).1), RowFinishes.of_withExpr fun h => (rest h).2⟩

theorem take {ps : List (Place × Option Bool)} {k : List Held → Row SourcePt}
    (rest : ∀ hs, OuterRow code a (k hs)) : OuterRow code a (takeHeld ps k) := by
  refine ⟨?_, RowFinishes.of_takeHeld fun hs => (rest hs).2⟩
  induction ps generalizing k with
  | nil => exact (rest []).1
  | cons pair ps ih =>
    obtain ⟨p, copy⟩ := pair
    rw [takeHeld]
    cases copy with
    | none => exact Keeps.outside _
    | some copy =>
      cases copy with
      | true => exact Keeps.read fun _ => ih fun _ => rest _
      | false => exact Keeps.consume fun _ => ih fun _ => rest _

theorem fourth (phase : pt.phase = 4) :
    OuterRow code a (stmtRow (fun q _ => q) prm src posInfo pt a fn pi) := by
  simp only [stmtRow, phase, show ¬ leavePhase 0 ≤ 4 from by decide, ↓reduceIte]
  apply take
  intro hs
  split
  · exact ret _
  · exact outside _

theorem result (kind : pi.stmt.prod = "return_stmt") (start : pt.phase = 0)
    (one : fn.results.length = 1) (single : pi.stmt.kids.filter (·.prod == "expr") = [e])
    (tail : tailArgs prm src fn e = none)
    (plain : ReferenceControls.expression prm src pt.fn e = true)
    (checked : noExchange prm src e = true)
    (atomic : atomicAround fn.body pt.pos = none) (whole : startsWhole fn.body = false)
    (temp : outsideOutputs code (hiddenName s!"ret{(0 : Nat)}" pt.pos) = true) :
    OuterRow code a (stmtRow (fun q _ => q) prm src posInfo pt a fn pi) := by
  simp only [ReferenceControls.expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
  obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, _⟩, _⟩ := plain
  simp only [stmtRow, routeReturn, start, kind, show ¬ leavePhase 0 ≤ 0 from by decide, ↓reduceIte,
    single, beq_self_eq_true, Bool.true_or, tail, call, object, instance_, atomic,
    Option.isSome_none, whole, Bool.false_eq_true, one, show List.range 1 = [0] from rfl,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, writeAll]
  apply eval checked
  intro h
  repeat' first
    | exact outside _
    | exact ret _
    | exact save temp (release rfl)
    | split

#print axioms fourth
#print axioms result

end OuterRow
end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

open ReferenceControls

def returnChecked (code : SiteCode) (fn : SourceFn) (p : SPos) (pi : PosInfo) : Bool :=
  let prm := code.base.params
  let src := code.base.source
  match pi.stmt.kids.filter (·.prod == "expr") with
  | [e] =>
    (partMove? pi.scope pi.stmt).isNone && fn.results.length == 1 &&
    (tailArgs prm src fn e).isNone && expression prm src fn.name e &&
    noExchange prm src e && (atomicAround fn.body p).isNone && !startsWhole fn.body &&
    outsideOutputs code (hiddenName s!"ret{(0 : Nat)}" p) &&
    afterEdge fn p 0 (followingWith fn.body p) &&
    afterEdge fn p (leavePhase 0) (testEdge fn.body p pi.stmt pi.next 0) &&
    afterEdge fn p (leavePhase 1) (testEdge fn.body p pi.stmt pi.next 1)
  | _ => false

def outerChecked (code : SiteCode) (roots : List String) : Bool :=
  code.base.source.fns.all fun fn => (bodyPositions fn.body).all fun p =>
    (posInfo fn p).all fun pi =>
      if pi.stmt.prod = "return_stmt" then returnChecked code fn p pi
      else statement code.base.params code.base.source fn.name fn p pi &&
        writesChecked code roots code.base.params code.base.source fn p pi

namespace OuterRow

variable {code : SiteCode} {roots : List String} {a : ActId} {pt : SourcePt}
  {fn : SourceFn} {pi : PosInfo} {row : Row SourcePt}

theorem localEdge (keep : Keeps code none a row) (go : RowFinishes localGo row) :
    OuterRow code a row := ⟨keep, go.mono fun _ h => .inl h⟩

theorem returning (kind : pi.stmt.prod = "return_stmt")
    (name : fn.name = pt.fn) (ok : returnChecked code fn pt.pos pi = true)
    (stage : phase pt.phase = true ∨ pt.phase = 4)
    (known : code.base.source.fn? pt.fn = some fn) (info : posInfo fn pt.pos = some pi)
    (plain : pt.caller = none) :
    OuterRow code a (sourceRowOf code.base.params code.base.source posInfo pt a) := by
  unfold returnChecked at ok
  dsimp only at ok
  split at ok
  · rename_i e single
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, Bool.not_eq_true', name] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨move, one⟩, tail⟩, expr⟩, safe⟩, atomic⟩, whole⟩, temp⟩, _⟩, left⟩, right⟩ := ok
    have list : listStage? code.base.params code.base.source pt.fn pi.stmt pt.phase = none := by
      simp [listStage?, kind, single]
    simp only [sourceRowOf, sourceRowWith, plain, known, info, list, move]
    simp only [phase, Bool.or_eq_true, beq_iff_eq] at stage
    rcases stage with ((start | first) | second) | last
    · exact result kind start one single tail expr safe atomic whole temp
    · simp only [stmtRow, first, Nat.le_refl, ↓reduceIte, Nat.sub_self]
      exact localEdge Keeps.edgeKeeps (edge_go left)
    · simp only [stmtRow, second, show leavePhase 0 ≤ leavePhase 1 from by decide, ↓reduceIte,
        show leavePhase 1 - leavePhase 0 = 1 from rfl]
      exact localEdge Keeps.edgeKeeps (edge_go right)
    · exact fourth last
  · cases ok

end OuterRow
end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

open ReferenceControls

namespace OuterRow

variable {code : SiteCode} {roots : List String} {a : ActId} {pt : SourcePt}
  {fn : SourceFn} {pi : PosInfo}

theorem statementRow (homes : Homes roots a pt) (plain : pt.caller = none)
    (known : code.base.source.fn? pt.fn = some fn) (info : posInfo fn pt.pos = some pi)
    (stage : phase pt.phase = true ∨ pt.phase = 4)
    (ok : statement code.base.params code.base.source pt.fn fn pt.pos pi = true)
    (checked : writesChecked code roots code.base.params code.base.source fn pt.pos pi = true) :
    OuterRow code a (sourceRowOf code.base.params code.base.source posInfo pt a) := by
  rcases stage with ordinary | fourthPhase
  · have keep := Keeps.source homes ok checked known info plain ordinary
    rw [show pt.inside = none by simp [SourcePt.inside, plain]] at keep
    exact localEdge keep (ReferenceControls.source ok known info plain ordinary)
  · have facts := ok
    simp only [statement, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none] at facts
    have move := facts.1.1.1.1.1
    have list : listStage? code.base.params code.base.source pt.fn pi.stmt pt.phase = none := by
      simp [listStage?, fourthPhase]
    simp only [sourceRowOf, sourceRowWith, plain, known, info, list, move]
    exact fourth fourthPhase

theorem plainRow (rows : code.hasRunRows = true) (checked : outerChecked code roots = true)
    (homes : Homes roots a pt) (plain : pt.caller = none)
    (stage : Allowed code pt ∨ pt.phase = 4) :
    OuterRow code a (code.plainRow pt a) := by
  have noLoop : code.isLoop pt.fn pt.pos = false := by
    cases h : code.isLoop pt.fn pt.pos with
    | false => rfl
    | true =>
      obtain ⟨s, mem, test⟩ := List.any_eq_true.mp h
      have form := eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows s mem)).1
      simp [form] at test
  unfold SiteCode.plainRow
  cases known : code.base.source.fn? pt.fn with
  | none =>
    simp only [sourceRowOf, sourceRowWith, plain, known]
    exact outside _
  | some fn =>
    simp only [noLoop, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have name : fn.name = pt.fn := by simpa using List.find?_some known
    have all := List.all_eq_true.mp checked fn (List.mem_of_find?_eq_some known)
    cases info : posInfo fn pt.pos with
    | none =>
      split
      · rename_i leaving
        obtain ⟨s, mem, test⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp leaving).2
        simp only [Bool.and_eq_true, beq_iff_eq] at test
        obtain ⟨⟨same, form⟩, pos⟩ := test
        have positions := SiteCode.hasRunRows.rows rows s mem fn (by rw [same]; exact known)
        rw [form] at positions
        obtain ⟨t, atPos⟩ := positions _ (List.mem_of_elem_eq_true pos)
        simp [posInfo, atPos] at info
      · simp only [sourceRowOf, sourceRowWith, plain, known, info]
        exact outside _
    | some pi =>
      have check := List.all_eq_true.mp all pt.pos (mem_bodyPositions_of_info info)
      rw [info, Option.all_some] at check
      split
      · apply localEdge Keeps.edgeKeeps
        apply edge_go
        split at check
        · unfold returnChecked at check
          dsimp only at check
          split at check
          · simp only [Bool.and_eq_true] at check
            exact check.1.1.2
          · cases check
        · simp only [statement, Bool.and_eq_true] at check
          exact check.1.1.1.1.2
      · rename_i notLeave
        have valid : phase pt.phase = true ∨ pt.phase = 4 := by
          rcases stage with (ordinary | ⟨leave, group⟩) | last
          · exact .inl ordinary
          · exact (notLeave (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr leave, group⟩)).elim
          · exact .inr last
        split at check
        · rename_i kind
          exact returning kind name check valid known info plain
        · rw [name] at check
          obtain ⟨ok, writes⟩ := Bool.and_eq_true_iff.mp check
          exact statementRow homes plain known info valid ok writes

#print axioms plainRow

end OuterRow
end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

def Located (code : SiteCode) (roots : List String) (a : ActId) (pt : SourcePt) : Prop :=
  Homes roots a pt ∧ (pt.caller = none → ReferenceControls.Allowed code pt ∨ pt.phase = 4)

namespace Located

variable {code : SiteCode} {roots : List String} {a : ActId} {pt q : SourcePt}
  {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
  {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}

theorem back (before : Located code roots a pt) (plain : q.caller = none)
    (valid : ReferenceControls.Allowed code q) :
    Located code roots a (backTo pt.inside q) := by
  refine ⟨before.1.back plain, ?_⟩
  cases pt.inside with
  | none => exact fun _ => .inl valid
  | some w =>
    simp only [backTo, MemberAt.next, plain]
    split <;> intro impossible <;> cases impossible

theorem site {s : SourceSite} (ok : ReferenceRun c.code)
    (tested : ReferenceControls.checked c.code = true) (checked : sharedNames c.code roots = true)
    (before : Located c.code roots f.act f.point)
    (run : Launch.Running c env m t f fs store evs ctl) (here : c.code.siteAt f.point = some s) :
    StandingFrames.LeadsAt (Located c.code roots) f (m.counts f.origin) m.store.acts
      (n.members.drop m.members.length) ctl := by
  have mem := List.mem_of_find?_eq_some here
  have form := eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.rows s mem)).1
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
      refine own_execRow_finishes t.reach ?_ row
      exact readRefs_finishes (homeIn f.point.inside f.act)
        (k := fun refs => .finish (.goto { f.point with caller := some (.launch none refs f.point.inside) }))
        (fun _ => .finish _ ⟨before.1, by intro impossible; cases impossible⟩) (usedRefs fn s.positions) []
    | true =>
      simp only [SiteCode.rowAt, here, siteRow, found, form, ready, ↓reduceIte] at row
      split at row
      · cases row
      · rename_i members made
        split at row
        · cases row
        · rename_i last target endsAt
          simp only [execRow] at row
          cases row
          constructor
          · have test := List.all_eq_true.mp tested s mem
            rw [found, Option.any_some] at test
            have valid := (Bool.and_eq_true_iff.mp test).1
            unfold ReferenceControls.resume at valid
            rw [endsAt, Option.all_some] at valid
            apply back before rfl
            rcases Bool.or_eq_true_iff.mp valid with ordinary | leave
            · exact .inl ordinary
            · obtain ⟨stage, group⟩ := Bool.and_eq_true_iff.mp leave
              exact .inr ⟨eq_of_beq stage, group⟩
          · intro j e actual _ _ _
            refine ⟨Homes.entry ok checked before.1 mem found form made actual _
              (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)), ?_⟩
            obtain ⟨p, _, created⟩ :=
              (ReferenceChecks.runEntries (c := c.code) (pt := f.point) form made).2 j e actual
            obtain ⟨_, _, ⟨_, _, called⟩ | own⟩ := RowReasons.siteMember_entry created
            · rw [called]
              intro impossible
              cases impossible
            · rw [own]
              unfold MemberAt.next
              split <;> intro impossible <;> cases impossible

theorem away (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (checked : outerChecked c.code roots = true) (past : Followed c env m L)
    (before : Located c.code roots f.act f.point) (run : Launch.Running c env m t f fs store evs ctl)
    (noSite : c.code.siteAt f.point = none) :
    StandingFrames.LeadsAt (Located c.code roots) f (m.counts f.origin) m.store.acts
      (n.members.drop m.members.length) ctl := by
  have same := Homes.sameInside ok past run noSite
  have keep : ∀ q : SourcePt, q.inside = f.point.inside → Homes roots f.act q := by
    intro q eq
    refine ⟨fun r hr => ?_, fun inside => before.1.2 (by rwa [eq] at inside)⟩
    rw [eq]
    exact before.1.1 r hr
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  have actual := ok.running past run
  rcases actual.2.1 noSite with plain | ⟨v, role⟩
  · simp only [SiteCode.rowAt, noSite, plain] at row
    have go : outerGo ctl := own_execRow_finishes t.reach
      (OuterRow.plainRow ok.rows checked before.1 plain (before.2 plain)).2 row
    rcases go with (⟨q, rfl, valid⟩ | ⟨_, _, q, rfl, valid⟩) | ⟨q, _, _, rfl, last⟩ | ⟨_, rfl⟩
    · exact ⟨keep q same, fun _ => .inl (.inl valid)⟩
    · exact ⟨keep q same, fun _ => .inl (.inl valid)⟩
    · exact ⟨keep q same, fun _ => .inr last⟩
    · trivial
  · have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
    by_cases last : f.point.phase = memberReturnPhase
    · have member := (actual.1 v inside).1.hasMember ok.rows
      simp only [SiteCode.rowAt, noSite, role, member, last, beq_self_eq_true, ↓reduceIte] at row
      apply StandingFrames.leadsAt_of_leadsTo
      exact own_execRow_finishes t.reach (v.handBack_finishes f.act trivial) row
    have next : ∀ q : SourcePt, q.inside = f.point.inside → Located c.code roots f.act q := by
      intro q eq
      refine ⟨keep q eq, ?_⟩
      intro plain
      simp [SourcePt.inside, plain, role] at eq
    rcases ReferenceControls.goes ok tested past run noSite role last with
      ⟨q, rfl⟩ | ⟨_, _, q, rfl⟩ <;> exact next q same

theorem reached (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (shared : sharedNames c.code roots = true) (checked : outerChecked c.code roots = true)
    (past : Followed c env m L) (live : m.ended = none) :
    StandingFrames.On (Located c.code roots) m := by
  induction past with
  | start =>
    intro y hy
    rw [List.mem_singleton.mp hy]
    refine StandingFrames.at_run rfl fun g hg => ?_
    rw [List.mem_singleton.mp hg]
    show Located c.code roots c.start.act (Code.entry c.code)
    constructor
    · refine ⟨fun r _ => ?_, fun inside => ?_⟩
      · simp [SourcePt.inside, c.code.entry_caller, homeIn, EntryStart.act]
      · simp [SourcePt.inside, c.code.entry_caller] at inside
    · intro _
      refine .inl (.inl ?_)
      change ReferenceControls.phase c.code.base.source.entryPt.phase = true
      unfold Source.entryPt
      split
      · unfold entryOf entryWith
        split <;> rfl
      · rfl
  | @step u z R src past move ih =>
    have active : u.ended = none := by
      cases ended : u.ended with
      | none => rfl
      | some value =>
        exfalso
        cases src <;> simp [stepAt, stepBy, stepStrand, Machine.hostMay, ended] at move
    refine (StandingFrames.stepAtFrame (K' := Located c.code roots) past.reached move (ih active)
      (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h) ?_).resolve_left (fun bad => bad live)
    intro g frame _ prior id which st lookup out events k row
    subst src
    obtain ⟨key, rest, run⟩ := RefersAsListed.runningRow (c := c) (env := env) (id := id)
      (n := z) move frame lookup row
    subst id
    cases here : c.code.siteAt g.point with
    | some s => exact site (n := z) ok tested shared prior run here
    | none => exact away (n := z) ok tested checked past prior run here

#print axioms reached

end Located

structure CheckedRoots (code : SiteCode) (roots : List String) : Prop where
  run : ReferenceRun code
  controls : ReferenceControls.checked code = true
  visible : code.visibleResume = true
  names : sourceNames code = true
  shared : sharedNames code roots = true
  members : memberWrites code roots = true
  outer : outerChecked code roots = true

namespace CheckedRoots

variable {c : Started SiteCode} {env : Env} {roots : List String}

theorem ordinary (ok : CheckedRoots c.code roots) : Ordinary c env := by
  intro m L t f fs store evs ctl past before run away active
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have mem := List.mem_of_find?_eq_some run.lookup
  have located := Located.reached ok.run ok.controls ok.shared ok.outer past run.live t mem f facing
  rcases (ok.run.running past run).2.1 away with plain | ⟨v, role⟩
  · have row := run.row
    change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
    simp only [SiteCode.rowAt, away, plain] at row
    have direct : t.reach.redirect = [] := by
      rw [ReplayPlaces.redirectOf]
      exact SiteCode.noAccumulations.redirects ok.run.direct past.reached t mem
    obtain ⟨keep, controls⟩ :=
      OuterRow.plainRow ok.run.rows ok.outer located.1 plain (located.2 plain)
    refine ⟨keep (acc := []) (evs := evs) (ctl := ctl) direct before row, ?_⟩
    have go : outerGo ctl := own_execRow_finishes t.reach controls row
    rcases go with (⟨q, eq, _⟩ | ⟨ends, rel, q, eq, _⟩) | ⟨q, ends, rel, eq, _⟩ | ret
    · exact .inl ⟨q, eq⟩
    · exact .inr (.inl ⟨ends, rel, q, eq⟩)
    · exact .inr (.inl ⟨ends, rel, q, eq⟩)
    · exact .inr (.inr ret)
  · refine ⟨before.member ok.run ok.controls ok.members located.1 past run away role (active v role), ?_⟩
    rcases ReferenceControls.goes ok.run ok.controls past run away role (active v role) with go | leave
    · exact .inl go
    · exact .inr (.inl leave)

theorem listing {m : Machine SourcePt} {L : Ledger} (ok : CheckedRoots c.code roots)
    (past : Followed c env m L) (live : m.ended = none) : RefersAsListed c env m L :=
  listed ok.run ok.controls ok.visible ok.names ok.ordinary past live

#print axioms ordinary
#print axioms listing

end CheckedRoots
end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

/-- The code supplies all checks. The history supplies the actual
initial activation, execution environment and ledger. -/
def Listings (code : SiteCode) : Prop :=
  ∀ {start : EntryStart} {formed : start.Formed} {env : Env} {m : Machine SourcePt} {L : Ledger},
    let c : Started SiteCode := ⟨code, start, formed⟩
    Followed c env m L → m.ended = none → RefersAsListed c env m L

theorem CheckedRoots.listings {code : SiteCode} {roots : List String}
    (ok : CheckedRoots code roots) : Listings code := by
  intro start formed env m L c past live
  exact CheckedRoots.listing (c := c) ok past live

namespace Listings

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
  {g : Frame SourcePt} {s : SourceSite} {x : String × List (Option ResolvedPlace)}

theorem launch (checked : Listings c.code) (past : Followed c env m L)
    (actual : LaunchingAt c env m g) (site : c.code.siteAt g.point = some s)
    (mem : x ∈ c.code.outerReferences s) :
    ∃ w, flowOf c.code.base.params c.code.base.source g.point = some w ∧
      (none ∈ x.2 ∨ ∃ q : ResolvedPlace, some q ∈ x.2 ∧ some q.toTargetPlace =
        ((L.atLaunch c.code.base.params c.code.base.source g).now w.reads g.act x.1).target.place) := by
  obtain ⟨u, prefixHistory, live, atSite⟩ := past.launchPrefix actual
  have listed := checked (start := c.start) (formed := c.formed) prefixHistory live
  obtain ⟨rooted, input⟩ := listed.launchInput atSite site mem
  exact Ledger.outerListed site rooted mem input

theorem atLedger (checked : Listings c.code)
    (actual : LaunchingAt c env m g) (site : c.code.siteAt g.point = some s)
    (mem : x ∈ c.code.outerReferences s) :
    ∃ w, flowOf c.code.base.params c.code.base.source g.point = some w ∧
      (none ∈ x.2 ∨ ∃ q : ResolvedPlace, some q ∈ x.2 ∧ some q.toTargetPlace =
        (((ledgerAt c env m).atLaunch c.code.base.params c.code.base.source g).now
          w.reads g.act x.1).target.place) :=
  launch checked (ledgerAt_followed actual.reached) actual site mem

#print axioms launch
#print axioms atLedger

end Listings
end Kernel.ReferenceRoots
