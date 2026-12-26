import Fixtures.DerivedSites
import Fixtures.SiteCertificates

open Kernel DerivedSites

def showSite (what : String) (src : Source) (fn : String) (outer : List SoloMember) (m : SoloMember) : IO Unit := do
  IO.println s!"== {what}"
  match src.fn? fn with
  | none => IO.println "no fn"
  | some f =>
    let c := MemberCtx.of secondCaseParams src f outer m
    IO.println s!"names {c.flow.names} closed {c.flow.closed} table {c.flow.table.length}"
    match memberOf secondCaseParams src f outer m with
    | none => IO.println "no member"
    | some (v, ok) =>
      IO.println s!"proved {ok} leaves {v.leaves} waits {v.mayWait}"
      for a in v.accesses do IO.println s!"  {reprStr (a.use, a.place.map fun p => (p.place, p.offsets, p.current), a.own)}"

#eval showSite "selection"
    (programOf (["fn pick(c: u64) -> result: unit pure {", array "a" 3, array "b" 3, "  let r = if c == 0_u64 {",
      "    give &a;", "  } else {", "    give &b;", "  }"] ++ times 3 ["    set r^[i] = i;"] ++ ["  return unit;", "}"]))
    "pick" [] (.iteration [3])
#eval showSite "parts" (parted "0_u64..2_u64" "4_u64..6_u64" ["  if 1_u64 <= r^.len {", "    set r^[0_u64] = 1_u64;", "    set a[2_u64] = 2_u64;", "  }"])
    "pick" [] (.statement [3, 0, 0] [3, 0, 0])
#eval showSite "rounds" (turning ["  let r = &a[0_u64..3_u64];"] (over "r" "set r^[i] = i;" ++ ["    set r = &a[3_u64..6_u64];"])) "main" [] (.iteration [3, 0, 0, 0, 0])
#eval showSite "rounds, straight" (turning ["  let r = &a[0_u64..3_u64];"] (["    for (i in 0_u64..3_u64) {", "      set r^[i] = i;", "    }", "    set r = &a[3_u64..6_u64];"])) "main" [] (.iteration [3, 0, 0])
#eval showSite "unlike" (unlike (over "r" "set r^[i] = i;" ++ ["    set r = &p^[1_u64..5_u64];"])) "main" [] (.iteration [4, 0, 0, 0, 0])
#eval showSite "unlike, first" (unlike ["    if 3_u64 <= r^.len {", "      set r^[0_u64] = 1_u64;", "      set b[0_u64] = 2_u64;", "    }",
      "    set r = &p^[1_u64..5_u64];"]) "main" [] (.statement [4, 0, 0, 0, 0] [4, 0, 0, 0, 0])

open SiteCertificates in
#eval show IO Unit from do
  let src := fill [] ["if i < 60_u64 {", "  let m = i + 1_u64;", "  let q = &c[m..64_u64];", "  set q^[0_u64] = i;", "}"]
      (first := outer)
  for l in certifiedOf src do
    let prm := secondCaseParams
    let some v := l.view prm src | IO.println "no view"
    let J := siteJudges prm src [] [l]
    let c := MemberCtx.of prm src l.f l.outer (.iteration l.loop)
    let accesses := (c.member.positions l.f).flatMap fun at_ => ((c.accessesAt at_).filter (!·.own)).map (at_, ·)
    let states := SitePair.states prm src { f := l.f, first := l.path, second := l.path } false
    for (at_, a) in accesses do for (at', b) in accesses do
      match a.place, b.place with
      | some p, some q =>
        if (a.use.writes || b.use.writes) && J.separateWith [] p q != .proved then
          IO.println s!"{accessText a} {accessText b}: accumulate {l.mayAccumulate prm src p} partial {pairPartial prm src p q} more {l.knowsMore src states at_ p} {l.knowsMore src states at' q}"
          let s : SitePair := { f := l.f, first := l.path, second := l.path }
          let compared : List SPt := { fn := l.f.name, pos := l.loop, tag := "header" } :: s.begins.toList ++ p.points
          let ids := (compared.filterMap fun q => states.lookup q).flatMap fun st => st.facts.map (·.id)
          for h in (states.lookup { fn := l.f.name, pos := at_ }).toList do
            for f in h.facts do if !ids.contains f.id then IO.println s!"   {f.id} {reprStr f.stated}"
          IO.println s!"   ranged {p.ranged} unfollowed {rangeUnfollowed prm src p} state none {(pairState prm src true p q false).isNone}"
      | _, _ => pure ()
    let _ := v
