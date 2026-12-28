import Fixtures.DerivedSites

open Kernel

#eval show IO Unit from do
  let dir : System.FilePath := "../tests/conformance/cases"
  let mut count := 0
  for file in (← dir.readDir) do
    let id := file.fileName
    unless id.startsWith "par2-" && id.contains "indexed" && id.endsWith ".wf" do continue
    let bytes ← IO.FS.readBinFile file.path
    let src := readSource (.node "program" (judgedItems (bytes.toList.map (·.toNat))))
    let prm := DerivedSites.params
    let sites := sitesOf prm src
    for decl in src.fns do
      let some f := src.fn? decl.name | continue
      for p in fnPositions f do
        let some pi := posInfo f p | continue
        unless pi.stmt.prod == "for_stmt" do continue
        count := count + 1
        let here := sites.filter (·.fn == f.name)
        let outer := (here.flatMap SourceSite.solo).filter fun m =>
          m.region.isPrefixOf p
        let s : SourceSite := { fn := f.name, first := p, form := loopForm pi.stmt, outer }
        let listed := here.any fun a => a.first == p && a.form == s.form
        let m := SoloMember.iteration p
        let c := MemberCtx.of prm src f outer m
        let unresolved := (c.accesses.filter (·.place.isNone)).length
        let why := if c.proved then [] else m.unproved prm src f (soloCode prm src f (outer ++ [m]))
        IO.println s!"INDEX {id} {f.name} {p} outer={outer.length} missing={unresolved} proved={c.proved} listed={listed} cells={(s.cells prm src).length} {why}"
  unless count == 81 do throw <| IO.userError s!"found {count} loops"
