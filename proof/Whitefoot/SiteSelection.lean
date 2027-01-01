module

public import Whitefoot.ReferenceChecks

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

/-- A list's successful map has a result for each entry, and no more. -/
theorem mapM_some_each {A B : Type} {f : A → Option B} :
    ∀ {l : List A} {ys : List B}, l.mapM f = some ys →
      ys.length = l.length ∧ ∀ x ∈ l, ∃ y ∈ ys, f x = some y
  | [], ys, h => by
    rw [List.mapM_nil] at h
    have h : some [] = some ys := h
    cases h
    exact ⟨rfl, by simp⟩
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases first : f a with
    | none =>
      rw [first] at h
      have h : none = some ys := h
      cases h
    | some y =>
      cases more : l.mapM f with
      | none =>
        rw [first, more] at h
        have h : none = some ys := h
        cases h
      | some zs =>
        rw [first, more] at h
        have h : some (y :: zs) = some ys := h
        cases h
        obtain ⟨len, each⟩ := mapM_some_each more
        refine ⟨by rw [List.length_cons, List.length_cons, len], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨y, List.mem_cons_self, first⟩
        · obtain ⟨z, hz, e⟩ := each x hx
          exact ⟨z, List.mem_cons_of_mem _ hz, e⟩

/-- A member's view preserves its waiting and control checks. -/
theorem memberOf_control {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember}
    {m : SoloMember} {cells : List String} {within : List InnerSite} {v : Member SitePlace × Bool}
    (h : memberOf prm src f outer m cells within = some v) :
    (MemberCtx.of prm src f outer m cells within).waits = v.1.mayWait ∧ m.leaves f = v.1.leaves := by
  unfold memberOf at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl⟩)

/-- The two control checks made for every member of a permitted site. -/
theorem permitted_control {prm : RowParams} {src : Source} {s : SourceSite}
    (ok : sitePermitted prm src s = true) {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember}
    (hm : m ∈ s.solo) :
    (MemberCtx.of prm src f s.outer m
      ((cellsOf prm src f s.outer s.serves s.solo).map (·.root)) s.inner).waits = false ∧
    m.leaves f = false := by
  unfold sitePermitted SourceSite.members membersOf at ok
  rw [fn] at ok
  dsimp only at ok
  cases views : s.solo.mapM (fun m => memberOf prm src f s.outer m
      ((cellsOf prm src f s.outer s.serves s.solo).map (·.root)) s.inner) with
  | none =>
    rw [views] at ok
    cases ok
  | some ms =>
    rw [views] at ok
    obtain ⟨v, hv, view⟩ := (mapM_some_each views).2 m hm
    have quiet := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 v hv
    obtain ⟨waits, leaves⟩ := memberOf_control view
    exact ⟨waits.trans (by simpa using (Bool.and_eq_true_iff.mp quiet).1),
      leaves.trans (by simpa using (Bool.and_eq_true_iff.mp quiet).2)⟩

/-- Waiting and leaving depend only on the source and row parameters.
Check them before constructing cell analyses and proving member obligations. -/
def quietSite (prm : RowParams) (src : Source) (s : SourceSite) : Bool :=
  (src.fn? s.fn).all fun f => s.solo.all fun m =>
    !m.leaves f && !MemberCtx.waitsIn prm src f m

def sitePermittedFast (prm : RowParams) (src : Source) (s : SourceSite) : Bool :=
  quietSite prm src s && sitePermitted prm src s

@[csimp] theorem sitePermitted_eq_fast : @sitePermitted = @sitePermittedFast := by
  funext prm src s
  unfold sitePermittedFast
  cases ok : sitePermitted prm src s with
  | false => simp
  | true =>
    have quiet : quietSite prm src s = true := by
      unfold quietSite
      cases fn : src.fn? s.fn with
      | none => rfl
      | some f =>
        apply List.all_eq_true.mpr
        intro m hm
        obtain ⟨waits, leaves⟩ := permitted_control ok fn hm
        have noWait : MemberCtx.waitsIn prm src f m = false := waits
        simp [leaves, noWait]
    simp [quiet]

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
def fits (prm : RowParams) (src : Source) (f : SourceFn) (granted : List SourceSite) (s : SourceSite) : Bool :=
  sitePermitted prm src s && ((granted.all fun g => !g.around s || sitePermitted prm src (g.holding prm src s)) &&
    handsBack prm src f (grant prm src granted s))

/-- How many statements from index `i` of the block at `b` of `f` the
longest permitted run holds that fits the sites granted before it, or 1 when no
run of two can start there. An extension needs a direct normal successor to the
next member (`SourceSite.direct`), so a join [WAIT-3] stays in the starter
between sites, and one after the new last member, which the starter takes at the
launch (`siteRow`). -/
def runLength (prm : RowParams) (src : Source) (f : SourceFn) (granted : List SourceSite) (outer : List SoloMember)
    (b : SPos) (i len : Nat) : Nat :=
  (List.range (len - i + 1)).foldl (fun best count =>
    let s : SourceSite := { fn := f.name, first := b ++ [i], count, outer }
    if best + 1 == count && s.direct src && (following f.body (b ++ [i + best])).isSome &&
        fits prm src f granted s then count
    else best) 1

/-- The sites `granted` with the runs of the block at `b` of `f`, which holds
`len` statements: from each index not yet in a run, the longest permitted run,
when it holds two statements or more. `fuel` bounds the scan. -/
def blockSites (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (b : SPos) (len : Nat) :
    Nat → List SourceSite → Nat → List SourceSite
  | 0, granted, _ => granted
  | fuel + 1, granted, i =>
    if len ≤ i then granted
    else
      let k := runLength prm src f granted outer b i len
      if 2 ≤ k then
        blockSites prm src f outer b len fuel (grant prm src granted { fn := f.name, first := b ++ [i], count := k, outer })
          (i + k)
      else blockSites prm src f outer b len fuel granted (i + 1)

/-- The form of a counted loop's site: certified where its header writes a
certificate [PAR-3]. -/
def loopForm (s : Tree) : SiteForm :=
  if (s.kids.find? (·.prod == "apart_clause")).isSome then .certified else .loop

/-- The site the statement at a position is, when it is a counted loop over a
`u64`, with a body to enter, whose iterations the judgment permits to overlap and
that fits the sites granted before it. -/
def loopSite (prm : RowParams) (src : Source) (f : SourceFn) (granted : List SourceSite) (outer : List SoloMember)
    (q : SPos) : Option SourceSite :=
  match posInfo f q with
  | some pi =>
    let site : SourceSite := { fn := f.name, first := q, form := loopForm pi.stmt, outer }
    if pi.stmt.prod == "for_stmt" && (enterWith f.body q 0).isSome &&
        ((siteBindings src f prm).lookup (loopBinder pi.stmt q)).any (·.isInt 64 false) &&
        fits prm src f granted site then some site else none
  | none => none

/-- The sites `granted` with those at and below the block at `b` of `f`, which
lies in the members `outer`: its runs, its counted loops, and those of the blocks
of its statements, each judged from the state its outermost site is launched in
with what the members it lies in establish [PAR-1, PAR-2]. A site is granted
after those it lies in, and only where it takes nothing from them (`fits`).
`fuel` bounds the depth. -/
def sitesIn (prm : RowParams) (src : Source) (f : SourceFn) :
    Nat → List SourceSite → List SoloMember → SPos → List SourceSite
  | 0, granted, _, _ => granted
  | fuel + 1, granted, outer, b =>
    match blockAt f.body b with
    | none => granted
    | some ss =>
      (List.range ss.length).foldl (init := blockSites prm src f outer b ss.length ss.length granted 0) fun granted i =>
        let p := b ++ [i]
        let outer := match granted.find? fun s => s.form == .run && s.positions.contains p with
          | some r => outer ++ [.statement r.first p]
          | none => outer
        let loop := loopSite prm src f granted outer p
        let outer := if loop.isNone then outer else outer ++ [.iteration p]
        (List.range (((stmtAt f.body p).map fun s => (blocksOf s).length).getD 0)).foldl
          (init := loop.elim granted (grant prm src granted)) fun granted k => sitesIn prm src f fuel granted outer (p ++ [k])

/-- The overlap sites of a source: in each block of each function, the
maximal runs [PAR-1] permits whose adjacent statements have direct normal
successors between them, scanned from the block's first statement, and each
counted loop whose iterations [PAR-2], or its certificate [PAR-3], permits to
overlap, where the sites it lies in keep their permission (`fits`). A function
is the one its name finds, as the machine finds it. -/
def sitesOf (prm : RowParams) (src : Source) : List SourceSite :=
  (src.fns.filterMap fun f => src.fn? f.name).flatMap fun f =>
    sitesIn prm src f ((f.body.map (·.tokens.length)).sum + 1) [] [] []

/-- A source's code with the sites the judgment derives for it. -/
def siteCodeOf (base : SourceCodeK) : SiteCode :=
  ⟨base, sitesOf base.params base.source⟩

end Kernel
