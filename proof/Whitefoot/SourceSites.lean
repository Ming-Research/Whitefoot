module

public import Whitefoot.Rows
public import Whitefoot.CopyNames
public import Whitefoot.MemberRows
public import Whitefoot.Concurrency
public import Whitefoot.SiteTable

/-!
# Overlap sites of a source, derived by the permission judgment (PAR-1 to PAR-3)

The construct table's rows (`Rows.lean`) run a source's statements one after
another. This file derives, from a source's derivation tree, the overlap sites
the judgments of `Permission.lean` permit (`sitesOf`): permitted runs of
adjacent statements of one block whose normal successors lead directly from
one member to the next, the iterations of a counted loop, and those of a loop
with a separation certificate. A member's view is `SiteReading.lean`'s, and
what the judgments ask of it `SiteJudges.lean`'s. A join required between
statements runs in the starting strand [WAIT-3]. The resulting code
(`SiteCode`) launches each site's members where the source reaches it, each
member running the source's own rows for its region (`MemberRows.lean`), and
uses the construct table's row at other points. The step before a launch reads
the reference variables declared outside the site that its members name, and the
launch gives each member their values (`usedRefs`). Overlapped or in order,
a member's last step writes back the bindings that outlive it (`boundRefs`).
If a reference names a place in the member's ending activation, the starter
keeps its previous binding (`MemberAt.handBack`). Only explicitly supplied sites can use this
transfer while the history proof requires derived sites to preserve outer
reference bindings. Whether the implementation
takes a site's permission is a machine input (`Env.overlap`). The code without
sites runs the same source statement by statement.

The members of a site may accumulate whole bindings declared outside them
[PAR-4]; the launch lists those as its cells (`SourceSite.cells`), of which the
machine gives each member a copy, combined at the join [WAIT-2]. A statement
that marks a cell writes the member's copy, which holds nothing before it, so
its row reads no old value (`SiteCode.marking`). The views (`SiteCode.views`) and the places they stand
for (`siteDenotes`) are right for sites the entry's first activation reaches
once each, in their order in the source.
-/

@[expose] public section


namespace Kernel

/-- What a site's members are: adjacent statements of one block [PAR-1], the
iterations of a counted loop [PAR-2], or those of one with an overlap
certificate [PAR-3]. -/
inductive SiteForm where
  | run
  | loop
  | certified
  deriving DecidableEq, Repr

/-- An overlap site: the function, the position of a run's first statement and
how many statements it holds, or the position of a counted loop, which is one
statement. `outer` are the members of sites it lies in, the outermost first,
whose own facts its members are judged with (`soloCode`). `inner` are the sites
granted inside its members: what a statement of one accesses is compared with what
the inner member it lies in knows alone, and the join of one is an access of the
member it lies in (`MemberCtx.joinAccesses`). -/
structure SourceSite where
  fn : String
  first : SPos
  count : Nat := 1
  form : SiteForm := .run
  outer : List SoloMember := []
  inner : List InnerSite := []
  deriving DecidableEq, Repr

/-- The positions of a site's statements, in order. -/
def SourceSite.positions (s : SourceSite) : List SPos :=
  (List.range s.count).map fun k => s.first.dropLast ++ [s.first.getLast?.getD 0 + k]

/-- Whether the statement at `p` of a run is its last or goes on at the next
one directly: its normal edge passes no join, invariant or header. The machine
goes from each member to the next, so what stood between them it would never
run. -/
def SourceSite.leadsOn (s : SourceSite) (f : SourceFn) (p : SPos) : Bool :=
  s.positions.getLast? == some p ||
    decide (followingWith f.body p = some ((p.dropLast ++ [p.getLast?.getD 0 + 1], 0), []))

/-- Whether each statement of a run but the last goes on at the next one
directly (`SourceSite.leadsOn`). -/
def SourceSite.direct (src : Source) (s : SourceSite) : Bool :=
  match src.fn? s.fn with
  | some f => s.positions.all (s.leadsOn f)
  | none => false

/-- A site's members as their views are read: a run's statements in order, and
for a counted loop its one iteration, which every iteration is. -/
def SourceSite.solo (s : SourceSite) : List SoloMember :=
  match s.form with
  | .run => s.positions.map (.statement s.first)
  | _ => [.iteration s.first]

/-- Where the judgment of accumulation serves for a site. -/
def SourceSite.serves (s : SourceSite) : Serves :=
  match s.form with
  | .run => .statements
  | .loop => .loop
  | .certified => .certificate

/-- The cells a site's members accumulate [PAR-4], in the order of their
numbers. -/
def SourceSite.cells (prm : RowParams) (src : Source) (s : SourceSite) : List SiteCell :=
  match src.fn? s.fn with
  | some f => cellsOf prm src f s.outer s.serves s.solo
  | none => []

/-- The views of a site's members, each with whether its obligations are
proved; none when one of them has no view. -/
def SourceSite.members (prm : RowParams) (src : Source) (s : SourceSite) : Option (List (Member SitePlace × Bool)) :=
  match src.fn? s.fn with
  | some f => membersOf prm src f s.outer s.serves s.solo s.inner
  | none => none

/-- The certified loop a site is, if its form is one. -/
def SourceSite.loops (src : Source) (s : SourceSite) : List CertifiedAt :=
  match s.form, src.fn? s.fn with
  | .certified, some f => [{ f, loop := s.first, outer := s.outer }]
  | _, _ => []

/-- A site as the judgment reads it, from its members' views. A certificate
whose steps do not read gives none. -/
def SourceSite.view (src : Source) (s : SourceSite) (ms : List (Member SitePlace)) : Option (SiteView SitePlace) :=
  match s.form, ms with
  | .run, ms => some (.run ms)
  | .loop, [m] => some (.loop m)
  | .certified, [m] =>
    match s.loops src with
    | [l] => l.steps.map fun steps => .certified { iteration := m, steps, location := l.location }
    | _ => none
  | _, _ => none

/-- Whether the separation certificate of each loop inside a site's member is
one the member proves by itself: an obligation of the member [PAR-1], which its
other obligations (`SoloMember.owesNothing`) leave out. It is judged on the code
the member is judged on. For a certified site in a larger run, also
respect a rejection at the original statement. Entering the member alone
can hide a preceding write that invalidated a range fact there. -/
def SourceSite.certificatesHold (prm : RowParams) (src : Source) (s : SourceSite) : Bool :=
  (s.loops src).all (fun l =>
    (l.judge prm src).isSome && (l.outer.isEmpty ||
      match ({ l with outer := [] } : CertifiedAt).verdict prm src with
      | .rejected _ => false
      | _ => true)) &&
  (src.fn? s.fn).all fun f => s.solo.all fun m => (fnPositions f).all fun p =>
    let l : CertifiedAt := { f, loop := p, outer := s.outer ++ [m] }
    !m.region.isPrefixOf p || l.clause.isNone || l.verdict prm src == .holds

/-- Whether the judgment permits a site's members to overlap: each has a view,
and [PAR-1], [PAR-2] or [PAR-3] permits the site of those views, whose
accumulated cells are the ones the launch lists. A member that waits or leaves
its statement is refused before any obligation is asked. -/
def sitePermitted (prm : RowParams) (src : Source) (s : SourceSite) : Bool :=
  match s.members prm src with
  | some ms => ms.all (fun x => !x.1.mayWait && !x.1.leaves) &&
      (s.view src (ms.map (·.1))).any fun v =>
        let J := judgesOf prm src ms (s.loops src)
        v.permits J && (((s.cells prm src).zipIdx.all fun (x, i) => v.acc J i == some x.how.told) &&
          s.certificatesHold prm src)
  | none => false

/-! ### The judgment for compiled code

Whether a member proves its obligations is the dearest question of the judgment
and the last that `Judges.pairPermits` needs, yet `memberOf` answers it with the
view. `sitePermittedLater` forms the views first and asks it only of a site whose
accesses and other conditions permit it. -/

/-- The judges that take every member's obligations as proved. -/
def Judges.ignoring {Q : Type} (J : Judges Q) : Judges Q := { J with obligations := fun _ => .proved }

section Ignoring

variable {Q : Type} (J : Judges Q)

theorem Member.barred_ignoring (m : Member Q) (h : m.barred J = false) : m.barred J.ignoring = false := by
  unfold Member.barred at h ⊢
  simp only [Bool.or_eq_false_iff] at h ⊢
  exact ⟨h.1, rfl⟩

theorem Judges.pairPermits_ignoring {serves : Serves} {all : List (Member Q)} {x y : Member Q}
    (h : J.pairPermits serves all x y = true) : J.ignoring.pairPermits serves all x y = true := by
  unfold Judges.pairPermits at h ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  exact ⟨⟨Member.barred_ignoring J x h.1.1, Member.barred_ignoring J y h.1.2⟩, h.2⟩

theorem Judges.runPermits_ignoring {ms : List (Member Q)} (h : J.runPermits ms = true) :
    J.ignoring.runPermits ms = true := by
  unfold Judges.runPermits at h ⊢
  simp only [List.all_eq_true, Bool.or_eq_true] at h ⊢
  intro i hi j hj
  refine (h i hi j hj).imp id fun e => ?_
  revert e
  cases ms[i]? with
  | none => exact id
  | some x =>
    cases ms[j]? with
    | none => exact id
    | some y => exact Judges.pairPermits_ignoring J

/-- What the judgment permits it also permits with every obligation taken as
proved. -/
theorem SiteView.permits_ignoring (v : SiteView Q) (h : v.permits J = true) : v.permits J.ignoring = true := by
  cases v with
  | run ms => exact Judges.runPermits_ignoring J h
  | loop it => exact Judges.pairPermits_ignoring J h
  | certified l =>
    have h : J.certifiedPermits l = true := h
    show J.ignoring.certifiedPermits l = true
    unfold Judges.certifiedPermits at h ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨h.1, Member.barred_ignoring J l.iteration h.2⟩

end Ignoring

/-- Every obligation proved, the judges are those that ignore what is not. -/
theorem judgesOf_proved (prm : RowParams) (src : Source) (vs : List (Member SitePlace))
    (ms : List (Member SitePlace × Bool)) (loops : List CertifiedAt) :
    judgesOf prm src (vs.map (·, true)) loops = (judgesOf prm src ms loops).ignoring := by
  have none : ((vs.map (·, true)).filter fun x => !x.2).map (·.1) = [] :=
    List.map_eq_nil_iff.mpr (List.filter_eq_nil_iff.mpr fun x hx => by
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
      simp)
  unfold judgesOf
  rw [none]
  simp [siteJudges, Judges.ignoring]

/-- A member's view with the question whether its obligations are proved, which
is answered when it is asked. -/
abbrev ViewLater := Member SitePlace × Thunk Bool

def ViewLater.asked (x : ViewLater) : Member SitePlace × Bool := (x.1, x.2.get)

/-- `memberOf` with the obligations left to be asked. -/
def memberLater (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (m : SoloMember)
    (cells : List String) (within : List InnerSite) : Option ViewLater :=
  let c := MemberCtx.of prm src f outer m cells within
  match m with
  | .statement _ p =>
    match posInfo f p with
    | none => none
    | some pi =>
      if (partMove? pi.scope pi.stmt).isSome || (c.bindsReference || pi.stmt.prod == "invariant_stmt") then none
      else some (c.view, Thunk.mk fun _ => c.proved)
  | .iteration _ => if c.bindsReference then none else some (c.view, Thunk.mk fun _ => c.proved)

theorem memberLater_asked (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (m : SoloMember)
    (cells : List String) (within : List InnerSite) :
    memberOf prm src f outer m cells within = (memberLater prm src f outer m cells within).map ViewLater.asked := by
  unfold memberOf memberLater
  cases m with
  | statement b p =>
    dsimp only
    cases posInfo f p with
    | none => rfl
    | some pi => dsimp only; split <;> rfl
  | iteration p => dsimp only; split <;> rfl

theorem mapM_asked {g : SoloMember → Option (Member SitePlace × Bool)} {g' : SoloMember → Option ViewLater}
    (h : ∀ m, g m = (g' m).map ViewLater.asked) (l : List SoloMember) :
    l.mapM g = (l.mapM g').map (List.map ViewLater.asked) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.mapM_cons, List.mapM_cons, h a, ih]
    cases g' a with
    | none => rfl
    | some x => cases rest.mapM g' <;> rfl

/-- `SourceSite.members` with the obligations left to be asked. -/
def SourceSite.membersLater (prm : RowParams) (src : Source) (s : SourceSite) : Option (List ViewLater) :=
  match src.fn? s.fn with
  | some f =>
    let cells := (cellsOf prm src f s.outer s.serves s.solo).map (·.root)
    s.solo.mapM fun m => memberLater prm src f s.outer m cells s.inner
  | none => none

theorem SourceSite.members_later (prm : RowParams) (src : Source) (s : SourceSite) :
    s.members prm src = (s.membersLater prm src).map (List.map ViewLater.asked) := by
  unfold SourceSite.members SourceSite.membersLater
  cases src.fn? s.fn with
  | none => rfl
  | some f => exact mapM_asked (fun m => memberLater_asked ..) s.solo

/-- `sitePermitted` for compiled code: whether the members prove their
obligations is asked only where everything else permits the site. -/
def sitePermittedLater (prm : RowParams) (src : Source) (s : SourceSite) : Bool :=
  match s.membersLater prm src with
  | some ls =>
    let views := ls.map (·.1)
    views.all (fun m => !m.mayWait && !m.leaves) &&
      (s.view src views).any fun v =>
        let rest := fun J => ((s.cells prm src).zipIdx.all fun (x, i) => v.acc J i == some x.how.told) &&
          s.certificatesHold prm src
        let J := judgesOf prm src (views.map (·, true)) (s.loops src)
        v.permits J &&
          if ls.all (·.2.get) then rest J
          else
            let J := judgesOf prm src (ls.map ViewLater.asked) (s.loops src)
            v.permits J && rest J
  | none => false

@[csimp] theorem sitePermitted_eq_later : @sitePermitted = @sitePermittedLater := by
  funext prm src s
  unfold sitePermitted sitePermittedLater
  rw [SourceSite.members_later]
  cases s.membersLater prm src with
  | none => rfl
  | some ls =>
    have views : (ls.map ViewLater.asked).map (·.1) = ls.map (·.1) := by
      rw [List.map_map]
      rfl
    have first : (ls.map ViewLater.asked).all (fun x => !x.1.mayWait && !x.1.leaves) =
        (ls.map (·.1)).all fun m => !m.mayWait && !m.leaves := by
      rw [List.all_map, List.all_map]
      rfl
    simp only [Option.map_some, views, first]
    congr 1
    congr 1
    funext v
    by_cases h : ls.all (·.2.get) = true
    · have same : ls.map ViewLater.asked = (ls.map (·.1)).map (·, true) := by
        rw [List.map_map]
        refine List.map_congr_left fun x hx => ?_
        show (x.1, x.2.get) = (x.1, true)
        rw [List.all_eq_true.mp h x hx]
      rw [ite_eq_left h, same]
    · rw [ite_eq_right h]
      cases hp : v.permits (judgesOf prm src (ls.map ViewLater.asked) (s.loops src)) with
      | false => simp
      | true =>
        have all := SiteView.permits_ignoring _ v hp
        rw [← judgesOf_proved prm src (ls.map (·.1))] at all
        simp only [all, Bool.true_and]

/-! The same with the answers `A` in the place of what the source gives. -/

/-- `cellsOf` from the reading of the function. -/
def cellsFrom (prm : RowParams) (src : Source) (c : FnReads) (flow : RefFlow) (outer : List SoloMember)
    (serves : Serves) (ms : List SoloMember) : List SiteCell :=
  let members := ms.map fun m => MemberCtx.ofRead c flow outer m
  (members.flatMap (·.candidates)).eraseDups.filterMap fun r =>
    (cellHow prm src serves members r).bind fun how => how.family?.map fun family => { root := r, how, family }

/-- `memberLater` from the reading of the function named `fn`. -/
def memberFrom {src : Source} (A : SiteAnswers src) (fn : String) (c : FnReads) (flow : RefFlow)
    (outer : List SoloMember) (m : SoloMember) (cells : List String) (within : List InnerSite) :
    Option ViewLater :=
  let k := MemberCtx.ofRead c flow outer m cells within
  let proved := Thunk.mk fun _ => A.ready c.f.name && ((A.unsigned () && k.owesNothing) || A.proved fn outer m)
  match m with
  | .statement _ p =>
    match posInfo c.f p with
    | none => none
    | some pi =>
      if (partMove? pi.scope pi.stmt).isSome || (k.bindsReference || pi.stmt.prod == "invariant_stmt") then none
      else some (k.view, proved)
  | .iteration _ => if k.bindsReference then none else some (k.view, proved)

/-- `sitePermitted` by the answers `A`. -/
def sitePermittedBy (prm : RowParams) (src : Source) (A : SiteAnswers src) (s : SourceSite) : Bool :=
  match A.function s.fn with
  | none => false
  | some (c, flow) =>
    let cells := cellsFrom prm src c flow s.outer s.serves s.solo
    match s.solo.mapM fun m => memberFrom A s.fn c flow s.outer m (cells.map (·.root)) s.inner with
    | some ls =>
      let views := ls.map (·.1)
      let loops := s.loops src
      views.all (fun m => !m.mayWait && !m.leaves) &&
        (s.view src views).any fun v =>
          let R := A.reads.look (A.reads.table (loops.map (·.pair.key false) ++ viewKeys views))
          let rest := fun J => (cells.zipIdx.all fun (x, i) => v.acc J i == some x.how.told) &&
            s.certificatesHold prm src
          let J := siteJudges prm src [] loops R
          v.permits J &&
            if ls.all (·.2.get) then rest J
            else
              let J := siteJudges prm src (((ls.map ViewLater.asked).filter fun x => !x.2).map (·.1)) loops R
              v.permits J && rest J
    | none => false

theorem memberFrom_direct {prm : RowParams} {src : Source} {fn : String} {f : SourceFn} (named : src.fn? fn = some f)
    (outer : List SoloMember) (m : SoloMember) (cells : List String) (within : List InnerSite) :
    memberFrom (.direct prm src) fn (.of prm src f) (.of (.of prm src f)) outer m cells within =
      memberLater prm src f outer m cells within := by
  have proved : (SiteAnswers.direct prm src).proved fn outer m =
      m.owesNothing prm src f (soloCode prm src f (outer ++ [m])) := by
    show (src.fn? fn).any _ = _
    rw [named]
    rfl
  unfold memberFrom
  rw [proved]
  rfl

theorem sitePermittedBy_direct (prm : RowParams) (src : Source) :
    sitePermittedBy prm src (.direct prm src) = sitePermitted prm src := by
  rw [show sitePermitted prm src = sitePermittedLater prm src from
    congrFun (congrFun sitePermitted_eq_later prm) src]
  funext s
  unfold sitePermittedBy sitePermittedLater SourceSite.membersLater SourceSite.cells
  cases named : src.fn? s.fn with
  | none =>
    have none_ : (SiteAnswers.direct prm src).function s.fn = none := by
      show (src.fn? s.fn).map _ = none
      rw [named]
      rfl
    simp only [none_]
  | some f =>
    have some_ : (SiteAnswers.direct prm src).function s.fn = some (.of prm src f, .of (.of prm src f)) := by
      show (src.fn? s.fn).map _ = _
      rw [named]
      rfl
    have cells : cellsFrom prm src (.of prm src f) (.of (.of prm src f)) s.outer s.serves s.solo =
        cellsOf prm src f s.outer s.serves s.solo := rfl
    have all : ∀ vs : List (Member SitePlace), ((vs.map (·, true)).filter fun x => !x.2).map (·.1) = [] := fun vs =>
      List.map_eq_nil_iff.mpr (List.filter_eq_nil_iff.mpr fun x hx => by
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
        exact Bool.false_ne_true)
    rw [some_]
    dsimp only
    rw [cells]
    simp only [memberFrom_direct named, SoloReader.look_table, judgesOf, all] <;> rfl

/-- Whether a site lies in a member of the site `g`. -/
def SourceSite.around (g s : SourceSite) : Bool :=
  g.fn == s.fn && g.solo.any fun m => (g.outer ++ [m]).isPrefixOf s.outer

/-- A site as the members around it read it. Its cells do not depend on the
sites granted inside it, so what is recorded stays right as more are. -/
def SourceSite.asInner (prm : RowParams) (src : Source) (s : SourceSite) : InnerSite where
  first := s.first
  outer := s.outer
  members := s.solo
  joins := (s.cells prm src).map fun c =>
    (c.root, match c.how with
      | .op _ _ => some c.how.key
      | .mark _ => none)

/-- A site with another granted too, which it holds where that one lies in one of
its own members. -/
def SourceSite.holding (prm : RowParams) (src : Source) (g s : SourceSite) : SourceSite :=
  if g.around s then { g with inner := g.inner ++ [s.asInner prm src] } else g

/-- Whether a site may be granted beside those of `granted`: the judgment
`permitted` (`sitePermitted`) permits it, and permits each that it lies in still, what is accessed inside its members
compared with what those know alone. Two layers of members share no fact an
earlier member establishes [PAR-1], so an outer site may rest on one that the
members of an inner site would lose, or conflict with what the join of the inner
one accesses. The outer one is then kept, and the inner one is not granted. -/
def fits (permitted : SourceSite → Bool) (prm : RowParams) (src : Source) (granted : List SourceSite) (s : SourceSite) : Bool :=
  permitted s && granted.all fun g => !g.around s || permitted (g.holding prm src s)

/-- The sites granted with one more. -/
def grant (prm : RowParams) (src : Source) (granted : List SourceSite) (s : SourceSite) : List SourceSite :=
  granted.map (·.holding prm src s) ++ [s]

/-- How many statements from index `i` of the block at `b` of `f` the
longest permitted run holds that fits the sites granted before it, or 1 when no
run of two can start there. An extension needs a direct normal successor to the
next member (`SourceSite.direct`), so a join [WAIT-3] stays in the starter
between sites, and one after the new last member, which the starter takes at the
launch (`siteRow`). -/
def runLength (permitted : SourceSite → Bool) (prm : RowParams) (src : Source) (f : SourceFn) (granted : List SourceSite) (outer : List SoloMember)
    (b : SPos) (i len : Nat) : Nat :=
  (List.range (len - i + 1)).foldl (fun best count =>
    let s : SourceSite := { fn := f.name, first := b ++ [i], count, outer }
    if best + 1 == count && s.direct src && (following f.body (b ++ [i + best])).isSome &&
        fits permitted prm src granted s then count
    else best) 1

/-- The sites `granted` with the runs of the block at `b` of `f`, which holds
`len` statements: from each index not yet in a run, the longest permitted run,
when it holds two statements or more. `fuel` bounds the scan. -/
def blockSites (permitted : SourceSite → Bool) (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (b : SPos)
    (len : Nat) :
    Nat → List SourceSite → Nat → List SourceSite
  | 0, granted, _ => granted
  | fuel + 1, granted, i =>
    if len ≤ i then granted
    else
      let k := runLength permitted prm src f granted outer b i len
      if 2 ≤ k then
        blockSites permitted prm src f outer b len fuel (grant prm src granted { fn := f.name, first := b ++ [i], count := k, outer })
          (i + k)
      else blockSites permitted prm src f outer b len fuel granted (i + 1)

/-- The name on the machine of the binder of the counted loop at `q`. -/
def loopBinder (s : Tree) (q : SPos) : String := binderName ((bindsIn s 0).headD "") (q ++ [0])

/-- The form of a counted loop's site: certified where its header writes a
certificate [PAR-3]. -/
def loopForm (s : Tree) : SiteForm :=
  if (s.kids.find? (·.prod == "apart_clause")).isSome then .certified else .loop

/-- The site the statement at a position is, when it is a counted loop over a
`u64`, with a body to enter, whose iterations the judgment permits to overlap and
that fits the sites granted before it. -/
def loopSite (permitted : SourceSite → Bool) (prm : RowParams) (src : Source) (f : SourceFn)
    (granted : List SourceSite) (outer : List SoloMember) (q : SPos) : Option SourceSite :=
  match posInfo f q with
  | some pi =>
    let site : SourceSite := { fn := f.name, first := q, form := loopForm pi.stmt, outer }
    if pi.stmt.prod == "for_stmt" && (enterWith f.body q 0).isSome &&
        ((siteBindings src f prm).lookup (loopBinder pi.stmt q)).any (·.isInt 64 false) &&
        fits permitted prm src granted site then some site else none
  | none => none

/-- The sites `granted` with those at and below the block at `b` of `f`, which
lies in the members `outer`: its runs, its counted loops, and those of the blocks
of its statements, each judged from the state its outermost site is launched in
with what the members it lies in establish [PAR-1, PAR-2]. A site is granted
after those it lies in, and only where it takes nothing from them (`fits`).
`fuel` bounds the depth. -/
def sitesIn (permitted : SourceSite → Bool) (prm : RowParams) (src : Source) (f : SourceFn) :
    Nat → List SourceSite → List SoloMember → SPos → List SourceSite
  | 0, granted, _, _ => granted
  | fuel + 1, granted, outer, b =>
    match blockAt f.body b with
    | none => granted
    | some ss =>
      (List.range ss.length).foldl (init := blockSites permitted prm src f outer b ss.length ss.length granted 0) fun granted i =>
        let p := b ++ [i]
        let outer := match granted.find? fun s => s.form == .run && s.positions.contains p with
          | some r => outer ++ [.statement r.first p]
          | none => outer
        let loop := loopSite permitted prm src f granted outer p
        let outer := if loop.isNone then outer else outer ++ [.iteration p]
        (List.range (((stmtAt f.body p).map fun s => (blocksOf s).length).getD 0)).foldl
          (init := loop.elim granted (grant prm src granted)) fun granted k =>
          sitesIn permitted prm src f fuel granted outer (p ++ [k])

/-- The overlap sites of a source: in each block of each function, the
maximal runs [PAR-1] permits whose adjacent statements have direct normal
successors between them, scanned from the block's first statement, and each
counted loop whose iterations [PAR-2], or its certificate [PAR-3], permits to
overlap, where the sites it lies in keep their permission (`fits`). A function
is the one its name finds, as the machine finds it. -/
def sitesOf (prm : RowParams) (src : Source) : List SourceSite :=
  (src.fns.filterMap fun f => src.fn? f.name).flatMap fun f =>
    sitesIn (sitePermitted prm src) prm src f ((f.body.map (·.tokens.length)).sum + 1) [] [] []

/-- `sitesOf` for compiled code: what each site asks is answered once. -/
def sitesOfTable (prm : RowParams) (src : Source) : List SourceSite :=
  let permitted := sitePermittedBy prm src (tabledAnswers prm src)
  (src.fns.filterMap fun f => src.fn? f.name).flatMap fun f =>
    sitesIn permitted prm src f ((f.body.map (·.tokens.length)).sum + 1) [] [] []

@[csimp] theorem sitesOf_eq_table : @sitesOf = @sitesOfTable := by
  funext prm src
  unfold sitesOfTable
  rw [tabledAnswers_direct, sitePermittedBy_direct]
  rfl

/-! ## The code with its sites -/

/-- Phase at which control leaves a run whose last statement is no call and
ends a scope: the starting strand takes that statement's edge. The source's own
rows use neither this phase nor the next. -/
def runLeavePhase : Nat := 18

/-- Phase of the point that launches a counted loop's iterations, reached from
the loop's header with the range they run over, and of the one the starting
strand goes on at when they have all ended, which holds no range. -/
def loopLaunchPhase : Nat := 19

/-- The reference variables declared outside the statements at `ps`, of one
block, that a statement there or one inside it names. -/
def usedRefs (f : SourceFn) (ps : List SPos) : List String :=
  match ps with
  | [] => []
  | p :: _ =>
    let names := (ps.flatMap fun q => ((stmtAt f.body q).toList.flatMap fun s => s.stmt.subtrees)).filterMap fun
      | .node "pbase" [.leaf x] => List.lookup x.text (scopeAt f p)
      | _ => none
    names.eraseDups.filter (isReference f ((fnPositions f).length + 1))

/-- The reference variables declared outside a member that it may bind, of those
in `outside`: what a statement of a run declares, which the statements after it
name, and what a statement at or below `region` assigns. -/
def boundRefs (f : SourceFn) (region : SPos) (outside : List String) : List String :=
  let names := (fnPositions f).filterMap fun q => do
    guard (region.isPrefixOf q)
    let b ← sourceBindingAt f q
    guard (b.declaration.all (· == region))
    return b.name
  names.eraseDups.filter fun n => outside.contains n && isReference f ((fnPositions f).length + 1) n

/-- Read the variables `names`, each in the activation `home` gives, before
the row that takes their values. A variable in scope holds the reference it was
bound to whether or not what that refers to still holds a value, so this asks
nothing of the reference [REF-2]: only a use through it does. -/
def readRefs (home : String → ActId) :
    List String → List (String × Held) → (List (String × Held) → Row SourcePt) → Row SourcePt
  | [], read, k => k read
  | n :: names, read, k => .read (Place.binding (home n) n) fun h => readRefs home names (read ++ [(n, h)]) k

/-- A launch passes references under names distinct from the machine's
copies. Each target, range base and key must lie outside the copies and
temporaries. References read from a plain store already meet this condition
(`SourceCopies.readRefs_agree`). -/
def SourcePt.refs (pt : SourcePt) : List (String × Held) :=
  match pt.caller with
  | some (.launch _ refs _) => refs.filter fun x =>
      x.2.targets.isSome && !x.1.startsWith copyPrefix && x.2.places.all Place.isOpen
  | _ => []

/-- The first point of a member that is a call the site's own strand reaches:
it keeps the caller, in whose activation its operands are selected. -/
def SourceSite.entry (s : SourceSite) (caller : ActId) (p : SPos) : SourcePt :=
  { fn := s.fn, pos := p, caller := some (.call caller) }

/-- The member can name the caller's bindings used in its operands,
including offsets. Give it a private reference to each distinct root.
No selector is evaluated and no binding's contents are read here. -/
def memberBindings (caller : ActId) (pi : PosInfo) : List (String × Held) :=
  let names := pi.stmt.subtrees.filterMap fun
    | .node "pbase" [.leaf x] => List.lookup x.text pi.scope
    | _ => none
  names.eraseDups.map fun n => ("%arg." ++ n, Held.ref (Place.binding caller n))

/-- Whether a statement is a call of a function of the source as a whole. -/
def callStatement (prm : RowParams) (src : Source) (s : Tree) : Bool :=
  s.prod == "expr_stmt" && (s.kids.head?.bind fun c => callOf prm src (.node "expr" [c])).isSome

/-- The bindings a function declares outside a member's region, in scope at the
member or not. -/
def boundOutside (f : SourceFn) (region : SPos) : List String :=
  (fnPositions f).flatMap fun p =>
    match stmtAt f.body p with
    | none => []
    | some s =>
      (if region.isPrefixOf p then [] else (bindsAfter s).map (binderName · p)) ++
        (List.range (blocksOf s).length).flatMap fun k =>
          if region.isPrefixOf (p ++ [k]) then [] else (bindsIn s k).map (binderName · (p ++ [k]))

/-- The names of a function a member at a region reads where it was launched:
those in scope there, the function's other bindings outside the region, and
what each reference parameter was passed on entry. -/
def namesOutside (f : SourceFn) (region : SPos) (scope : List String) : List String :=
  scope ++ boundOutside f region ++ f.refParams.map entryName

/-- The member the statement at `p` is, launched by activation `act` from
inside `inside`. The bindings declared outside it are those in scope at the
statement, with what it declares itself: a statement after the site names
them. The launch passes the same `refs` to every member. Only a reference
named in this statement is read from its copy. An unused copy can still
hold the value from before a sibling handed back a new binding. -/
def runMember (fn : String) (f : SourceFn) (inside : Option MemberAt) (act : ActId) (p : SPos) (pi : PosInfo)
    (refs : List String) : MemberAt :=
  ⟨fn, p, reaching inside act, outerNames inside act pi.here,
    refs.filter (usedRefs f [p]).contains,
    seenNames inside act (namesOutside f p pi.here),
    boundRefs f p pi.here⟩

/-- The entry a site makes of one of its statements. A call launched outside
any member evaluates its operands in the launching activation
(`memberCallRow`); every other statement runs its own rows (`MemberAt.row`). A
statement that moves a part of a binding is refused: the view resolves no such
place, and the binding it ends is released in a row of its own [WIN-3]. So is
one that does not lead to the next directly (`SourceSite.leadsOn`), as where a
started call is joined between them [WAIT-3]. Each gets the values `refs` of the
reference variables declared outside the site. -/
def siteMember (prm : RowParams) (src : Source) (s : SourceSite) (f : SourceFn) (inside : Option MemberAt)
    (act : ActId) (refs : List (String × Held)) (p : SPos) : Except String (SourcePt × List (String × Held)) :=
  match posInfo f p with
  | none => .error "no statement at a member's position"
  | some pi =>
    match partMove? pi.scope pi.stmt with
    | some _ => .error "a member that moves a part of a binding"
    | none =>
      if !s.leadsOn f p then .error "a member that the next does not directly follow"
      else if inside.isNone && callStatement prm src pi.stmt then .ok (s.entry act p, memberBindings act pi ++ refs)
      else
        let w := runMember s.fn f inside act p pi (refs.map (·.1))
        .ok (w.next { fn := s.fn, pos := p }, w.inputs ++ refs)

/-- The member an iteration of the counted loop at `q` is. Its binder is its
own; the bindings outside it are the others in scope at the loop's header. -/
def loopMember (fn : String) (f : SourceFn) (inside : Option MemberAt) (act : ActId) (q : SPos) (pi : PosInfo)
    (refs : List String) : MemberAt :=
  let scope := pi.header.filter (· != loopBinder pi.stmt q)
  ⟨fn, q ++ [0], reaching inside act, outerNames inside act scope, refs,
    seenNames inside act (namesOutside f (q ++ [0]) scope),
    boundRefs f (q ++ [0]) pi.header⟩

/-- Whether a site's members can be launched at a point: the point holds what
they are given, or a run's members name no reference variable declared outside
it. -/
def SourceSite.ready (s : SourceSite) (f : SourceFn) (pt : SourcePt) : Bool :=
  match pt.caller with
  | some (.launch _ _ _) => true
  | _ => (usedRefs f s.positions).isEmpty

/-- The cells a launch lists: each the binding of the activation that the
strand names it in. -/
def SourceSite.launchCells (prm : RowParams) (src : Source) (s : SourceSite) (pt : SourcePt) (act : ActId) :
    List Cell :=
  (s.cells prm src).map fun c =>
    { cell := Place.binding ((pt.inside.map fun w => w.home act c.root).getD act) c.root, family := c.family }

/-- Launch a site's members. A run launches its statements in source order,
and the starter takes the final statement's normal edge once all members have
completed; a final call's edge that ends a scope is taken at the call's own
phase after it, any other statement's at `runLeavePhase`. Where they name
reference variables declared outside the run, the strand reads those first and
goes to the point that holds their values. A counted loop
launches one member for each value of the range its header read, that value
bound to the member's own binder, and the starter takes the loop's exit. -/
def siteRow (prm : RowParams) (src : Source) (s : SourceSite) (pt : SourcePt) (act : ActId) : Row SourcePt :=
  match src.fn? s.fn with
  | none => .outside "a site in no function of the source"
  | some f =>
    match s.form with
    | .run =>
      if s.ready f pt then
        match s.positions.mapM (siteMember prm src s f pt.inside act pt.refs) with
        | .error why => .outside why
        | .ok ms =>
          match s.positions.getLast?.bind (fun p => (followingWith f.body p).map (p, ·)) with
          | none => .outside whyNormalExit
          | some (last, target) =>
            let next := stmtContinuation posInfo f last target
            let called := (posInfo f last).any fun pi => callStatement prm src pi.stmt
            let phase := if next.1 == (last, 1) && !called then runLeavePhase else next.1.2
            .finish (.overlap ms (s.launchCells prm src pt act) (backTo pt.inside { fn := s.fn, pos := next.1.1, phase }))
      else
        readRefs (homeIn pt.inside act) (usedRefs f s.positions) [] fun refs =>
          .finish (.goto { pt with caller := some (.launch none refs pt.inside) })
    | _ =>
      match posInfo f s.first, enterWith f.body s.first 0, pt.caller with
      | some pi, some (first, _), some (.launch (some (lower, upper)) _ _) =>
        let w := loopMember s.fn f pt.inside act s.first pi (pt.refs.map (·.1))
        .finish (.overlap ((List.range (upper - lower).toNat).map fun (k : Nat) =>
            (w.next { fn := s.fn, pos := first.1, phase := first.2 },
              (loopBinder pi.stmt s.first, Held.owned (.int 64 false (lower + k))) :: (w.inputs ++ pt.refs)))
          (s.launchCells prm src pt act)
          (backTo pt.inside { fn := s.fn, pos := s.first, phase := loopLaunchPhase }))
      | _, _, _ => .outside whyNormalExit

/-- The point at which a member that is a call of `g`, at `pos`, returns. -/
def memberReturn (prm : RowParams) (g : SourceFn) (fn : String) (pos : SPos) (caller : ActId) : SourcePt :=
  { fn, pos, phase := if (prm.discarded { fn, pos } g).isSome then discardPhase else memberReturnPhase,
    caller := some (.call caller) }

theorem memberReturn_returns (prm : RowParams) (g : SourceFn) (fn : String) (pos : SPos) (caller : ActId) :
    (memberReturn prm g fn pos caller).returnsMember = true := by
  simp only [memberReturn, SourcePt.returnsMember, SourcePt.callAct?]
  split <;> rfl

/-- Evaluate a member's call in the saved caller's activation. Its
continuation returns from the member and leaves the source edge to the
starter. As at the launch (`siteMember`), a statement that moves a part of a
binding is refused. -/
def memberCallRow (prm : RowParams) (src : Source) (pt : SourcePt) (caller : ActId) : Row SourcePt :=
  match (src.fn? pt.fn).bind (fun f => posInfo f pt.pos) with
  | none => .outside whyNormalExit
  | some pi =>
    if pi.stmt.prod == "expr_stmt" then
      match partMove? pi.scope pi.stmt with
      | some _ => .outside "a member that moves a part of a binding"
      | none =>
        match pi.stmt.kids.head?.bind (fun call => callOf prm src (.node "expr" [call])) with
        | some (g, args) =>
          let resume := pi.next.map fun _ => memberReturn prm g pt.fn pt.pos caller
          callRow (fun q _ => q) prm src caller pi.scope pi.fuel g args [] resume
        | none => .outside "a member with no call of a function of the source"
    else .outside "a member that is no expression statement"

/-- The header of a counted loop that is a site: it reads the binder and the
loop's bound, as the loop's own header does, then the reference variables
declared outside the loop that it names, and goes to the point that launches
the iterations, or past the loop where the range is empty. -/
def loopHeaderRow (f : SourceFn) (pt : SourcePt) (act : ActId) : Row SourcePt :=
  match posInfo f pt.pos with
  | none => .outside whyNormalExit
  | some pi =>
    .read (Place.binding act (loopBinder pi.stmt pt.pos)) fun i =>
      .read (Place.binding act (hiddenName "upper" pt.pos)) fun u =>
        match i, u with
        | .owned (.int 64 false lower), .owned (.int 64 false upper) =>
          if lower < upper then
            readRefs (fun _ => act) (usedRefs f [pt.pos]) [] fun refs => .finish (.goto { pt with
              phase := loopLaunchPhase, caller := some (.launch (some (lower, upper)) refs none) })
          else .finish (.goto { pt with phase := leavePhase 1 })
        | _, _ => .outside "a counted loop binder that is no u64"

/-- After the iterations of a counted loop that is a site: each had a binder of
its own, so the starting strand gives the loop's binder the value the last
update gives it, the upper endpoint, and goes back to the header, whose test
leaves the loop. -/
def loopEndRow (f : SourceFn) (pt : SourcePt) (act : ActId) : Row SourcePt :=
  match posInfo f pt.pos with
  | none => .outside whyNormalExit
  | some pi =>
    .read (Place.binding act (hiddenName "upper" pt.pos)) fun u =>
      match u with
      | .owned (.int 64 false upper) =>
        .write (Place.binding act (loopBinder pi.stmt pt.pos)) (.owned (.int 64 false upper))
          (.finish (.goto { pt with phase := 2 }))
      | _ => .outside "a counted loop binder that is no u64"

/-- A source's code, `base`, with runs of its statements, and counted loops of
it, made overlap sites. -/
structure SiteCode where
  base : SourceCodeK
  sites : List SourceSite

/-- The site launched at a point: a run at its first statement, but for the
member that statement is, or where the values its members are given have been
read, and a counted loop where its header has read its range. -/
def SiteCode.siteAt (c : SiteCode) (pt : SourcePt) : Option SourceSite :=
  c.sites.find? fun s => s.fn == pt.fn && s.first == pt.pos &&
    match s.form, pt.caller with
    | .run, none => pt.phase == 0
    | .run, some (.member w) => pt.phase == 0 && w.region != s.first
    | .run, some (.launch none _ _) => pt.phase == 0
    | .run, _ => false
    | _, some (.launch (some _) _ _) => true
    | _, _ => false

/-- The expected preparation list depends only on the row selected
at this source point, independently of its node and of the store. -/
def SiteCode.preparationNames (c : SiteCode) (pt : SourcePt) : Option (List String) := do
  let s ← c.siteAt pt
  let f ← c.base.source.fn? s.fn
  match s.form with
  | .run => if s.ready f pt then none else some (usedRefs f s.positions)
  | _ => none

/-- A run is launched at the first point of its first statement. -/
theorem SiteCode.siteAt_run {c : SiteCode} {pt : SourcePt} {s : SourceSite} (site : c.siteAt pt = some s)
    (form : s.form = .run) : pt.phase = 0 := by
  have at_ := List.find?_some site
  cases role : pt.caller with
  | none => simp only [form, role, Bool.and_eq_true, beq_iff_eq] at at_; exact at_.2
  | some r =>
    cases r with
    | call _ => simp [form, role] at at_
    | member _ => simp only [form, role, Bool.and_eq_true, beq_iff_eq] at at_; exact at_.2.1
    | launch range _ _ =>
      cases range with
      | none => simp only [form, role, Bool.and_eq_true, beq_iff_eq] at at_; exact at_.2
      | some _ => simp [form, role] at at_

/-- A point that reaches a run is at its phase of the source's rows. -/
theorem SiteCode.siteAt_run_source {c : SiteCode} {pt : SourcePt} {s : SourceSite} (site : c.siteAt pt = some s)
    (form : s.form = .run) : pt.sourcePhase = pt.phase := by
  have at_ := List.find?_some site
  unfold SourcePt.sourcePhase
  split
  · rename_i role
    simp [form, role] at at_
  · rfl

/-- Whether the statement at a position is a member of a run of the code. -/
def SiteCode.inRun (c : SiteCode) (fn : String) (p : SPos) : Bool :=
  c.sites.any fun s => s.fn == fn && s.form == .run && s.positions.contains p

/-- Whether a counted loop of the code is a site. -/
def SiteCode.isLoop (c : SiteCode) (fn : String) (q : SPos) : Bool :=
  c.sites.any fun s => s.fn == fn && s.form != .run && s.first == q

/-- Whether a member is of a site of the code: a statement of a run, or the
body of a counted loop. -/
def SiteCode.hasMember (c : SiteCode) (w : MemberAt) : Bool :=
  c.inRun w.fn w.region || (w.region.getLast? == some 0 && c.isLoop w.fn w.region.dropLast)

/-- The row at a point of the source outside any member: the construct
table's, but at the header of a counted loop that is a site, after its
iterations, and at the edge out of a run. -/
def SiteCode.plainRow (c : SiteCode) (pt : SourcePt) (act : ActId) : Row SourcePt :=
  match c.base.source.fn? pt.fn with
  | none => sourceRowOf c.base.params c.base.source posInfo pt act
  | some f =>
    if pt.phase == 2 && c.isLoop pt.fn pt.pos then loopHeaderRow f pt act
    else if pt.phase == loopLaunchPhase && c.isLoop pt.fn pt.pos then loopEndRow f pt act
    else if pt.phase == runLeavePhase && c.inRun pt.fn pt.pos then
      edge (fun q _ => q) c.base.params posInfo f act pt.pos 0 [] (followingWith f.body pt.pos)
    else sourceRowOf c.base.params c.base.source posInfo pt act

/-- Whether the statement at a position marks a cell of a site of the code it
lies in. -/
def SiteCode.marks (c : SiteCode) (fn : String) (p : SPos) : Bool :=
  match c.base.source.fn? fn with
  | none => false
  | some f =>
    c.sites.any fun s => s.fn == fn && s.solo.any fun m =>
      m.region.isPrefixOf p &&
        let x := MemberCtx.of c.base.params c.base.source f s.outer m
        ((x.stmt? p).bind (x.markAt p)).any fun (r, _) => (s.cells c.base.params c.base.source).any (·.root == r)

/-- The code as a member runs it: an assignment that marks a cell displaces no
value. A member's own copy of the cell holds none until the member marks it
[WAIT-2], and what the assignment would release, an integer or a `Bool`, has no
release [STOR-3]. -/
def SiteCode.marking (c : SiteCode) : SiteCode :=
  { c with base := { c.base with params := { c.base.params with
      displaced := fun src pt act =>
        if c.marks pt.fn pt.pos then some .vacant else c.base.params.displaced src pt act } } }

/-- The row at a point of a code with sites: a site's launch, or the step
before it that reads what its members are given, a step of a
member, its last step with the lifetime check in `Row.handBackEach`,
or the row the source has there. -/
def SiteCode.rowAt (c : SiteCode) (pt : SourcePt) (act : ActId) : Row SourcePt :=
  match c.siteAt pt with
  | some s => siteRow c.base.params c.base.source s pt act
  | none =>
    match pt.caller with
    | none => c.plainRow pt act
    | some (.call caller) =>
      if c.inRun pt.fn pt.pos then
        if pt.returnsMember then .finish (.ret [])
        else if pt.phase == 0 then memberCallRow c.base.params c.base.source pt caller
        else sourceRowOf c.base.params c.base.source posInfo pt act
      else sourceRowOf c.base.params c.base.source posInfo pt act
    | some (.member w) =>
      if c.hasMember w then
        if pt.phase == memberReturnPhase then w.handBack act
        else w.row act (c.marking.plainRow { pt with caller := none } act)
      else sourceRowOf c.base.params c.base.source posInfo pt act
    | some (.launch _ _ _) => sourceRowOf c.base.params c.base.source posInfo pt act

instance : Code SiteCode SourcePt where
  entry c := c.base.source.entryPt
  rowAt := SiteCode.rowAt

/-- What holds of each of the rows a code with sites is made of holds of its
row at every point. A member runs the rows of `SiteCode.marking`. -/
theorem SiteCode.rowAt_cases (c : SiteCode) (pt : SourcePt) (act : ActId) {K : Row SourcePt → Prop}
    (launch : ∀ s, c.siteAt pt = some s → K (siteRow c.base.params c.base.source s pt act))
    (source : K (sourceRowOf c.base.params c.base.source posInfo pt act))
    (plain : pt.caller = none → K (c.plainRow pt act))
    (ret : K (.finish (.ret []))) (back : ∀ w : MemberAt, K (w.handBack act))
    (call : ∀ a, pt.caller = some (.call a) → pt.phase = 0 → c.inRun pt.fn pt.pos = true →
      K (memberCallRow c.base.params c.base.source pt a))
    (member : ∀ w, pt.caller = some (.member w) → c.hasMember w = true →
      K (w.row act (c.marking.plainRow { pt with caller := none } act))) : K (Code.rowAt c pt act) := by
  show K (c.rowAt pt act)
  cases site : c.siteAt pt with
  | some s =>
    simp only [SiteCode.rowAt, site]
    exact launch s site
  | none =>
    cases role : pt.caller with
    | none =>
      simp only [SiteCode.rowAt, site, role]
      exact plain role
    | some role' =>
      cases role' with
      | call a =>
        simp only [SiteCode.rowAt, site, role]
        split
        · rename_i here
          split
          · exact ret
          · split
            · rename_i entry
              exact call a role (beq_iff_eq.mp entry) here
            · exact source
        · exact source
      | member w =>
        simp only [SiteCode.rowAt, site, role]
        split
        · rename_i here
          split
          · exact back w
          · exact member w role here
        · exact source
      | launch _ _ _ =>
        simp only [SiteCode.rowAt, site, role]
        exact source

/-- A source's code with the sites the judgment derives for it. -/
def siteCodeOf (base : SourceCodeK) : SiteCode :=
  ⟨base, sitesOf base.params base.source⟩

/-- The judges of a code's sites: those of all their members. -/
def SiteCode.judges (c : SiteCode) : Judges SitePlace :=
  let src := c.base.source
  judgesOf c.base.params src (c.sites.flatMap fun s => (s.members c.base.params src).getD [])
    (c.sites.flatMap (·.loops src))

/-- The view of each site of a code whose entry reaches the code's sites in
their order, each once, and calls no function with a site: the first overlap
case is one. The key, an origin and how many sites it reached before, names a
site of no other code, so statements about any source read the view at the
launch (`viewsAt`, `LaunchViews.lean`). -/
def SiteCode.views (c : SiteCode) : Views SitePlace := fun o n =>
  if o.isEmpty then
    match c.sites[n]? with
    | some s => (s.view c.base.source (((s.members c.base.params c.base.source).getD []).map (·.1))).getD (.run [])
    | none => .run []
  else .run []

/-- The place a view's place stands for at a site the root context reaches in
the entry's activation `act` (`EntryStart.act`): the binding of that activation it
names, where a statement of a run that is its member makes the access itself
(`SitePlace.direct`). What a statement inside a member accesses may be reached
under a condition only, and no place is given for it here. A binding is found
through no word. -/
def siteDenotesIn (act : ActId) : Denotes SitePlace := fun o _ =>
  { place := fun _ q x => o = [] ∧ q.direct = true ∧ ∃ r, (q.place = ⟨.binding r, []⟩ ∧ q.current = none) ∧ x = Place.binding act r
    words := fun _ _ _ => False
    found := fun _ _ _ _ => False }

/-- `siteDenotesIn` as a function: the place a view's place stands for, if
any (`sitePlaceIn_eq_some_iff`). -/
def sitePlaceIn? (act : ActId) (o : StrandId) (_ _ : Nat) (q : SitePlace) : Option Place :=
  match o, q.direct, q.place, q.current with
  | [], true, ⟨.binding r, []⟩, none => some (Place.binding act r)
  | _, _, _, _ => none

/-- The places a view stands for where the entry receives nothing, so that
its activation is the root context's first. -/
def siteDenotes : Denotes SitePlace := siteDenotesIn ([], 0)

def sitePlace? : StrandId → Nat → Nat → SitePlace → Option Place := sitePlaceIn? ([], 0)

/-! ## The code with sites and the code without -/

section Bridge

variable {C₁ C₂ P : Type} [Code C₁ P] [Code C₂ P]

/-- Two codes with the same row at every point take the same step from every
machine. -/
theorem rowStep_of_rows {c₁ : C₁} {c₂ : C₂} (h : ∀ pt act, Code.rowAt c₁ pt act = Code.rowAt c₂ pt act)
    (env : Env) (m : Machine P) (st : Strand P) : rowStep c₁ env m st = rowStep c₂ env m st := by
  have hr : (Code.rowAt c₁ : P → ActId → Row P) = Code.rowAt c₂ := funext fun pt => funext (h pt)
  unfold rowStep
  rw [hr]

theorem stepStrand_of_rows {c₁ : C₁} {c₂ : C₂} (h : ∀ pt act, Code.rowAt c₁ pt act = Code.rowAt c₂ pt act)
    (env : Env) (m : Machine P) (s : StrandId) : stepStrand c₁ env m s = stepStrand c₂ env m s := by
  have hr : rowStep c₁ env = rowStep c₂ env := funext fun m => funext (rowStep_of_rows h env m)
  unfold stepStrand
  rw [hr]

theorem stepBy_of_rows {c₁ : C₁} {c₂ : C₂} (h : ∀ pt act, Code.rowAt c₁ pt act = Code.rowAt c₂ pt act)
    (env : Env) (m : Machine P) (s : StrandId) : stepBy c₁ env m s = stepBy c₂ env m s := by
  unfold stepBy
  rw [stepStrand_of_rows h]

end Bridge

/-- A code with no site has its source's row at every point. -/
theorem SiteCode.rowAt_base {c : SiteCode} (h : c.sites = []) (pt : SourcePt) (act : ActId) :
    Code.rowAt c pt act = Code.rowAt c.base pt act := by
  show SiteCode.rowAt c pt act = sourceRowOf c.base.params c.base.source posInfo pt act
  have none : c.siteAt pt = none := by simp [SiteCode.siteAt, h]
  have run : ∀ fn p, c.inRun fn p = false := fun _ _ => by simp [SiteCode.inRun, h]
  have loop : ∀ fn p, c.isLoop fn p = false := fun _ _ => by simp [SiteCode.isLoop, h]
  have member : ∀ w, c.hasMember w = false := fun _ => by simp [SiteCode.hasMember, run, loop]
  have plain : c.plainRow pt act = sourceRowOf c.base.params c.base.source posInfo pt act := by
    unfold SiteCode.plainRow
    split
    · rfl
    · simp [run, loop]
  simp only [SiteCode.rowAt, none, run, member, plain, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- A code with no site takes the steps of its source's code. -/
theorem SiteCode.stepBy_nil {c : SiteCode} (h : c.sites = []) (env : Env) (m : Machine SourcePt) (s : StrandId) :
    stepBy c env m s = stepBy c.base env m s :=
  stepBy_of_rows (fun pt act => SiteCode.rowAt_base h pt act) env m s

/-- A code with sites starts where its source's code starts. -/
theorem SiteCode.start_base (c : SiteCode) : (Machine.start c : Machine SourcePt) = Machine.start c.base :=
  rfl

end Kernel

namespace Kernel

/-- An instance a call names is one the parameters give. -/
theorem instanceOf?_target {prm : RowParams} {src : Source} {caller : String} {marked : Option String} {e : Tree}
    {t : CallTarget} {as : List Tree} (h : instanceOf? prm src caller marked e = some (t, as)) :
    ∃ at_, prm.target caller at_ = some t := by
  unfold instanceOf? at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (obtain ⟨t', found, eq⟩ := Option.map_eq_some_iff.mp h
       cases eq
       obtain ⟨tok, _, found⟩ := Option.bind_eq_some_iff.mp found
       exact ⟨_, found⟩)

theorem readRefs_finishes {Q : Control SourcePt → Prop} (home : String → ActId)
    {k : List (String × Held) → Row SourcePt} (rest : ∀ refs, RowFinishes Q (k refs)) :
    ∀ (names : List String) (read : List (String × Held)), RowFinishes Q (readRefs home names read k)
  | [], read => rest read
  | _ :: names, _ => .read _ _ fun _ => readRefs_finishes home rest names _

end Kernel
