import Fixtures.OverlapStates

namespace TmpEnded
open Kernel Fixture OverlapStatesProbe

def report (what source : String) (plain : Bool) : List String :=
  match DeclaredPlaces.treeOf source with
  | none => ["no tree"]
  | some tree =>
    let S := subject tree (if plain then some [] else none)
    let bad := S.steps.filter (·.value.isNone)
    [s!"== {what} plain={plain} sites={reprStr (S.code.sites.map fun s => (s.fn, s.first, s.count))}"] ++ S.failures ++
    bad.flatMap fun s =>
      let a := S.read s.here
      let pt := SPt.of s.here.frame.point
      match S.state pt, s.before with
      | some st, some y =>
        let own := S.value s.here s.here.wit
        let r := S.reach own s.here.given (SPt.of y.frame.point) (S.read y) (S.value y y.wit) 8 pt
        [s!"at {label s.here}, into {match SymCode.into S.F.sym pt with | .step .. => "step" | .join .. => "join" | .invariant .. => "inv" | .header .. => "header" | .continuation .. => "cont" | .entry _ => "entry"}",
         s!"reach {r.isSome}; covers {StatementInstances.coversB st a own}; alike {r.map fun z => alike st z.1 a}"] ++
        st.roots.map fun (x, v) => s!"  root {x} ver {v}: content {repr (contentIn (evalAll _ own st) v)} store {repr ((a.place x).bind a.store.get?)}"
      | _, _ => ["no state"]

def base (extra : List String) : String := text [] (["  let x = 0_u64;", "  let y = x;", "  let a = 1_u64;", "  let r = &a;",
  "  if y == 0_u64 {", "    let k = 5_u64;"] ++ extra ++ ["  }", "  set y = 1_u64;", "  set x = 2_u64;"])

#eval show IO Unit from do
  let ls := report "ended" (base ["    set r = &k;"]) true ++ report "ended" (base ["    set r = &k;"]) false ++
      report "to x" (base ["    set r = &x;"]) true ++ report "to x" (base ["    set r = &x;"]) false ++
      report "no set" (base ["    set k = 3_u64;"]) true ++
      report "block" (text [] ["  let x = 0_u64;", "  let y = x;", "  let a = 1_u64;", "  let r = &a;", "  if y == 0_u64 {",
        "    let k = 5_u64;", "    set r = &k;", "    if r^ == 5_u64 {", "      set y = 7_u64;", "    }", "  } else {", "    set y = 2_u64;", "  }", "  set y = 1_u64;", "  set x = 2_u64;"]) true ++ report "inside" endedInside true ++ report "inside" endedInside false
  throw (IO.userError ("\n".intercalate ls))

end TmpEnded
