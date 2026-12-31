import Fixtures.StateJudgments

/-! Probe (#2305): what the join of `JoinedRanges.rebound 2 3` reads of each
input's length, with the formation facts as they are and with each literal
they name written as its constant. -/

namespace JoinedRangesProbe

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

def rebound : String :=
  fnProgram "pick(a: u64) -> r: u64 pure" [] ["let v = array_filled::<u64, 4>(value: 1_u64);",
    "let x = &v[1_u64..2_u64];", "if a == 1_u64 {", "  set x = &v[2_u64..3_u64];", "}",
    "set x^[0_u64] = 5_u64;", "return a;"]

def constants {σ : StateSetting} (st : State σ) : State σ :=
  { st with facts := st.facts.map fun f =>
      match f.stated with
      | .rel (.cmp .eq a b) =>
        if f.source == .formation then
          { f with stated := .rel (.cmp .eq a (b.substMany (b.names.map fun x => (x, st.termOf x)))) }
        else f
      | _ => f }

def report : Except String String := do
  let some tree := treeOf rebound | .error "no tree"
  let c := symOf tree none (paramsFor [])
  let σ := sourceStateSettingOf (typeDeclsOf tree)
  let x := binderName "x" [1]
  let mut out := ""
  for (p, into) in c.table do
    if let .join j fork ins := into then
      let some fk := Kernel.stateAt c srcDerives fork | .error "no fork"
      let ends := ins.filterMap fun (q, acts) => (Kernel.stateAt c srcDerives q).map (·.applyAll acts)
      for (name, sts) in [("as is", ends), ("constants", ends.map constants)] do
        let remaining := joinRemaining σ sts
        out := out ++ s!"{p.fn} {p.pos} {name}: inputs {remaining.length} of {ins.length}, x at {(fk.rootVer x)}\n"
        for (i, s) in remaining do
          let len := (s.rootVer x).bind s.extentOf?
          let bs : List Bounded := [{ x0 := none, v := "L", ends := (len.map fun y => (i, y)).toList }]
          let least := inputSup σ s i bs { F := { terms := [(.name "L", -1)] }, state := false }
          let facts := s.facts.filterMap fun f => if f.source == .formation then some f.stated.names else none
          out := out ++ s!"  input {i}: length {len}, readPlain {len.any s.readPlain}, sup of -len {least}\n    {facts}\n"
        let st := join σ j fk sts
        let len := (st.rootVer x).bind st.extentOf?
        let bounds := st.facts.filter fun f => f.source == .join && len.any f.stated.names.contains
        let goal : Stated := .rel (.cmp .lt (.lit 64 false 0) (.name (len.getD "")))
        out := out ++ s!"  joined length {len}, bounds {bounds.map fun f => f.stated.names}, 0 < len " ++
          s!"{ObligationProblem.derivesValues st [] [] goal}\n"
  return out

#eval match report with
  | .ok s => IO.println s
  | .error e => throw (IO.userError e)

end JoinedRangesProbe
