module

public import Whitefoot.ReferenceChecks
public import Whitefoot.SiteTable

/-! # The overlap sites that a source's code takes (PAR-1 to PAR-3)

The judgments permit a site by what its members access (`sitePermitted`). A
member can also bind a reference variable that outlives it. Its site is taken
only where the checks of `ReferenceChecks.lean` hold of it beside the sites
taken before it, since the proof that the table of references lists every
binding speaks of all the sites of a function at once
(`SelectedReferences.lean`). A site that the checks refuse runs in the order of
the source.
-/

@[expose] public section


namespace Kernel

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
      if (partMove? pi.scope pi.stmt).isSome || (!k.outputsKnown || pi.stmt.prod == "invariant_stmt") then none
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

/-- A site with another granted too, whose members it holds where that one lies
in one of its own. -/
def SourceSite.holding (prm : RowParams) (src : Source) (g s : SourceSite) : SourceSite :=
  if g.around s then { g with inner := g.inner ++ [s.asInner prm src] } else g

/-- The sites granted with one more. -/
def grant (prm : RowParams) (src : Source) (granted : List SourceSite) (s : SourceSite) : List SourceSite :=
  granted.map (·.holding prm src s) ++ [s]

/-- Whether a site may be granted beside those of `granted`: the judgment permits
it, and permits each that it lies in still, what is accessed inside its members
compared with what those know alone. Two layers of members share no fact an
earlier member establishes [PAR-1], so an outer site may rest on one that the
members of an inner site would lose, or conflict with the accesses of its join.
The outer site is then kept and the inner site declined.
Every reference that a member of one of them then hands back is
one that the proof of the table follows (`handsBack`) [REF-1, REF-2]. -/
def fits (permitted : SourceSite → Bool) (prm : RowParams) (src : Source) (f : SourceFn) (granted : List SourceSite) (s : SourceSite) : Bool :=
  permitted s && ((granted.all fun g => !g.around s || permitted (g.holding prm src s)) &&
    handsBack prm src f (grant prm src granted s))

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
        fits permitted prm src f granted s then count
    else best) 1

/-- The sites `granted` with the runs of the block at `b` of `f`, which holds
`len` statements: from each index not yet in a run, the longest permitted run,
when it holds two statements or more. `fuel` bounds the scan. -/
def blockSites (permitted : SourceSite → Bool) (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (b : SPos) (len : Nat) :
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

/-- The form of a counted loop's site: certified where its header writes a
certificate [PAR-3]. -/
def loopForm (s : Tree) : SiteForm :=
  if (s.kids.find? (·.prod == "apart_clause")).isSome then .certified else .loop

/-- The site the statement at a position is, when it is a counted loop over a
`u64`, with a body to enter, whose iterations the judgment permits to overlap and
that fits the sites granted before it. -/
def loopSite (permitted : SourceSite → Bool) (prm : RowParams) (src : Source) (f : SourceFn) (granted : List SourceSite) (outer : List SoloMember)
    (q : SPos) : Option SourceSite :=
  match posInfo f q with
  | some pi =>
    let site : SourceSite := { fn := f.name, first := q, form := loopForm pi.stmt, outer }
    if pi.stmt.prod == "for_stmt" && (enterWith f.body q 0).isSome &&
        ((siteBindings src f prm).lookup (loopBinder pi.stmt q)).any (·.isInt 64 false) &&
        fits permitted prm src f granted site then some site else none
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
          (init := loop.elim granted (grant prm src granted)) fun granted k => sitesIn permitted prm src f fuel granted outer (p ++ [k])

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

/-- A source's code with the sites the judgment derives for it. -/
def siteCodeOf (base : SourceCodeK) : SiteCode :=
  ⟨base, sitesOf base.params base.source⟩

end Kernel
