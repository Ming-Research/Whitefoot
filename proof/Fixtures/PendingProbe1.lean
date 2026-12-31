import Fixtures.PendingTerm

namespace MemberProbe.CopyCases.Pending
open Kernel DerivedSites
set_option maxHeartbeats 0

def showUse (a : FootAccess SitePlace) : String :=
  s!"    write {a.use.writes} cell {a.use.cell?} own {a.own} place {reprStr a.place}"
def showView (s : SourceSite) : String :=
  let v := viewOf s
  let ms := v.footMembers
  "\n".intercalate (s!"  permits {v.permits termCode.code.judges}" :: ms.flatMap fun m => s!"   member" :: m.accesses.map showUse)
def queries : List (Query String) :=
  [0, 1].flatMap fun a => [0, 1].flatMap fun b => [.ne (.at a) (.at b), .lt (.at a) (.at b), .le (.at a) (.at b)]
def showPairs (s : SourceSite) : String :=
  let ps := ((viewOf s).footMembers.flatMap fun m => m.accesses.filterMap (·.place)).eraseDups
  let R := memberReads base.params src
  "\n".intercalate (ps.flatMap fun p => ps.map fun q =>
    s!"   {reprStr p.place} {p.here} / {reprStr q.place} {q.here}: {termCode.code.judges.separate p q == .proved} row {rowSeparates src p q} never {siteNever R none p q} same {sameOffsets R p q} answers {queries.map (siteAnswers R none p q)}")

#eval show IO Unit from do
  IO.println s!"sites {reprStr sites}"
  for s in sites do
    IO.println s!" {reprStr s.first} {reprStr s.form}"
    IO.println (showView s)
    IO.println (showPairs s)

#eval show IO Unit from do
  for i in List.range 60 do
    let m := schedule i
    let y := pick m
    let st := m.strand? y
    IO.println s!"step {i} strand {y} act {(st.bind (·.frames.head?)).map (·.act)} point {reprStr ((st.bind (·.frames.head?)).map (·.point))} pending {(st.map (·.pending.length))} trace {m.trace.size}"
  let m := schedule 26
  for e in m.store.roots do
    IO.println s!"{reprStr e}"

end MemberProbe.CopyCases.Pending
