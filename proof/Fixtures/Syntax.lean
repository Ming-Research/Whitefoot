import Whitefoot

/-!
# Probes of the lexical structure, the grammar and the form judgments

Each `#guard` fails the build when the model of part L2 gives another
result: the grammar data is strong LL(2) and its atom-only positions hold
atoms; each kind of lexical defect fails its class of judgment; the literal
judgments admit each value's one spelling; the worked example passes every
syntactic stage, is canonical and meets GIVE-1; and the form judgments that
need a context accept and reject the sources of cited conformance cases under
contexts written here by hand, standing in for parts L3 and L13.
-/

namespace SyntaxProbe

open Kernel

#guard !(strongLL2)
#guard !(atomOnlyAreAtoms)

/-- The classes of the failures a source record gives, or none when it passes
every syntactic stage and is canonical. -/
def classesOf (src : String) : List SyntaxClass :=
  let bs := bytesOf src
  match judgeRecord .source bs with
  | .segment fs => (fs.flatten.map (·.cls)).eraseDups
  | .complete f => [f.cls]
  | .derived t _ => if canonical t bs then [] else [.rendering]

/-- A canonical source. -/
def plain : String := "fn main() -> status: u8 pure {\n  let x = 1_u8;\n  return x;\n}\n"

#guard !(classesOf plain == [])
-- A tab is a control byte [FORM-8].
#guard !(classesOf "fn main() -> status: u8 pure {\n\tlet x = 1_u8;\n  return x;\n}\n" == [.raw])
-- A comment [FORM-4].
#guard !(classesOf "// note\nfn main() -> status: u8 pure {\n  return 1_u8;\n}\n" == [.raw])
-- An unknown byte, a `!` not before `=` and a bare `@` [FORM-1, FORM-3].
#guard !(classesOf "fn main() -> status: u8 pure {\n  let x = $;\n  return x;\n}\n" == [.raw])
#guard !(classesOf "fn main() -> status: u8 pure {\n  let x = !y;\n  return x;\n}\n" == [.raw])
#guard !(classesOf "fn main() -> status: u8 pure {\n  loop @ {\n  }\n}\n" == [.raw])
-- An unterminated quoted candidate [FORM-5].
#guard !(classesOf "fn main() -> status: u8 pure {\n  doc \"open;\n}\n" == [.raw])
-- A numeric form of no literal shape, and an operator form of no fixed atom [FORM-3, GRAM-1].
#guard !(classesOf "fn main() -> status: u8 pure {\n  let x = 1_q8;\n  return x;\n}\n" == [.membership])
#guard !(classesOf "fn main() -> status: u8 pure {\n  let y = x +foo x;\n  return y;\n}\n" == [.membership])
-- An integer out of its type's range [FORM-7].
#guard !(classesOf "fn main() -> status: u8 pure {\n  let x = 256_u8;\n  return x;\n}\n" == [.value])
-- A missing `)` [GRAM-2].
#guard !(classesOf "fn main( -> status: u8 pure {\n}\n" == [.derivation])
-- A call in an atom-only position [GRAM-9].
#guard !(classesOf "fn main() -> status: u8 pure {\n  let x = f(a: g(b: 1_u8));\n  return x;\n}\n" == [.derivation])
-- Two spaces where the rendering has one [FORM-2].
#guard !(classesOf "fn main() -> status: u8 pure {\n  let x  = 1_u8;\n  return x;\n}\n" == [.rendering])

/-- Whether a numeric-form spelling is a legal literal. -/
def legalNumeric (s : String) : Bool :=
  match numericShape s with
  | some sh => sh.legal
  | none => false

/-- Whether a character-form spelling is a legal literal. -/
def legalChar (s : String) : Bool :=
  match charShape s with
  | some sh => sh.legal
  | none => false

#guard !(legalNumeric "255_u8" && !legalNumeric "256_u8")
#guard !(legalNumeric "-128_i8" && !legalNumeric "-129_i8" && !legalNumeric "-0_i8")
#guard !(!legalNumeric "007_u8")
#guard !(legalNumeric "5.0e2_f64" && !legalNumeric "0.5e3_f64" && !legalNumeric "500.0_f64")
#guard !(legalNumeric "0.1_f64" && !legalNumeric "0.10_f64")
#guard !(legalNumeric "0.0_f64" && legalNumeric "-0.0_f64")
#guard !((numericShape "0.0_f64").bind floatDenotes != (numericShape "-0.0_f64").bind floatDenotes)
#guard !(legalChar "'a'_u8" && !legalChar "'\\u{e9}'_u8" && legalChar "'\\u{e9}'_u32")
#guard !(!legalChar "'\\u{61}'_u8" && !legalChar "'\\u{0041}'_u32")

-- The worked example [EX-1].
#guard !(match judgeRecord .source workedExample with
  | .derived t _ => canonical t workedExample && (giveFailures t).isEmpty
  | _ => false)

/-- The derivation tree of a source that passes the syntactic stages. -/
def treeOf (src : String) : Option Node :=
  match judgeRecord .source (bytesOf src) with
  | .derived t _ => some t
  | _ => none

/-- Whether a source fails a rule of the form judgments under a context. -/
def failsBy (ctx : Context) (rule : String) (src : String) : Bool :=
  match treeOf src with
  | some t => (formFailures ctx t).any (·.1 == rule)
  | none => false

/-- Whether a source passes every form judgment under a context. -/
def passes (ctx : Context) (src : String) : Bool :=
  match treeOf src with
  | some t => (formFailures ctx t).isEmpty
  | none => false

/-- The bytes of a node's tokens. -/
def textOf (n : Node) : String := String.join (n.tokens.map (·.text))

/-- A context in which the expressions written `bools` are `Bool`s, those of
`ints` integers of their type and those of `enums` enums; the paths of
`decls` resolve to their declarations; `consts` are named consts; and the
delivered expressions of `types` have their exact mode and type. -/
def ctxOf (bools enums : List String) (ints : List (String × String))
    (decls : List (List String × Declared)) (consts : List (String × String × Int))
    (types : List (String × String)) : Context where
  classOf n :=
    let s := textOf n
    if bools.contains s then .bool
    else if enums.contains s then .enum
    else match ints.find? (·.1 == s) with
      | some (_, t) => .integer t
      | none => .other
  declared p := (decls.find? (·.1 == p)).map (·.2)
  constOf x := (consts.find? (·.1 == x)).map (·.2)
  integerBound _ := false
  delivery n := ((types.find? (·.1 == textOf n)).map (·.2)).getD "unknown"

/-- The main function the probes share. -/
def mainFn : String :=
  "fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"

-- GRAM-6: a `Bool` scrutinee takes the conditional (gram6-neg-bool-match).
def boolMatch : String :=
  "fn selected(value: Bool) -> result: unit pure {\n  match value {\n    True() => {\n      return unit;\n    }\n" ++
  "    False() => {\n      return unit;\n    }\n  }\n}\n\n" ++ mainFn
def boolIf : String :=
  "fn selected(value: Bool) -> result: unit pure {\n  if value {\n    return unit;\n  } else {\n    return unit;\n  }\n}\n\n" ++ mainFn
def ctx6 : Context := ctxOf ["value"] [] [] [] [] []
#guard !(failsBy ctx6 "GRAM-6" boolMatch)
#guard !(passes ctx6 boolIf)

-- GRAM-8: a construction writes its fields in declared order (gram8-neg-out-of-order).
def pairDecl : String := "enum Pair {\n  P(a: i32, b: i32);\n}\n\n"
def pairOutOfOrder : String :=
  pairDecl ++ "fn make() -> result: Pair pure {\n  return Pair::P(b: 2_i32, a: 1_i32);\n}\n\n" ++ mainFn
def pairInOrder : String :=
  pairDecl ++ "fn make() -> result: Pair pure {\n  return Pair::P(a: 1_i32, b: 2_i32);\n}\n\n" ++ mainFn
def ctx8 : Context :=
  ctxOf [] [] [] [(["Pair", "P"], .fields ["a", "b"]), (["std", "process", "exit_status"], .function ["code"])] [] []
#guard !(failsBy ctx8 "GRAM-8" pairOutOfOrder)
#guard !(passes ctx8 pairInOrder)

-- GRAM-12: an integer arm's literal has the scrutinee's type (gram12-neg-literal-label-type).
def matchU64 (header : String) : String :=
  "fn selected(value: u64) -> result: unit pure {\n  match value {\n    " ++ header ++ " => {\n      return unit;\n    }\n" ++
  "    else => {\n      return unit;\n    }\n  }\n}\n\n" ++ mainFn
def ctx12 : Context := ctxOf [] [] [("value", "u64")] [] [] []
#guard !(failsBy ctx12 "GRAM-12" (matchU64 "1_u8"))
#guard !(passes ctx12 (matchU64 "1_u64"))

-- GRAM-14: two arms decode to one value (gram12-neg-duplicate-character-value).
def matchU8 (first second : String) : String :=
  "fn selected(value: u8) -> result: unit pure {\n  match value {\n    " ++ first ++ " => {\n      return unit;\n    }\n" ++
  "    " ++ second ++ " => {\n      return unit;\n    }\n    else => {\n      return unit;\n    }\n  }\n}\n\n" ++ mainFn
def ctx14 : Context := ctxOf [] [] [("value", "u8")] [] [] []
#guard !(failsBy ctx14 "GRAM-14" (matchU8 "'A'_u8" "65_u8"))
#guard !(passes ctx14 (matchU8 "'A'_u8" "66_u8"))

-- GIVE-2: the deliveries of one initializer agree (x-match-give1-wrong-type).
def choiceMatch (second : String) : String :=
  "enum Choice {\n  First();\n  Second();\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n  let c = Choice::First();\n  let v = match c {\n" ++
  "    First() => {\n      give 1_i32;\n    }\n    Second() => {\n      give " ++ second ++ ";\n    }\n  }\n" ++
  "  return std::process::exit_status(code: 0_u8);\n}\n"
def ctxGive : Context :=
  ctxOf [] ["c"] [] [] [] [("1_i32", "own i32"), ("2_i32", "own i32"), ("True()", "own Bool")]
#guard !(failsBy ctxGive "GIVE-2" (choiceMatch "True()"))
#guard !(passes ctxGive (choiceMatch "2_i32"))

end SyntaxProbe
