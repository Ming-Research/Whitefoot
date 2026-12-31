module

public import Whitefoot.Lexer

/-!
# The worked example (EX-1)

The complete program of appendix C, line by line. `lake exe syntax` checks
that these lines are the bytes of the appendix's fence, and
`Fixtures/Syntax.lean` that the program passes every syntactic stage, is its
own canonical rendering and passes GIVE-1 (`WorkedExampleCanonical` states
it).
-/

@[expose] public section


namespace Kernel

/-- The lines of the worked example, without their line ends [EX-1]. -/
def workedExampleLines : List String := [
  -- spec EX-1 542b6bbb740f8025
  "alias ExitStatus = std::process::ExitStatus;",
  -- spec EX-1 65350c7defb8bc57
  "alias exit_status = std::process::exit_status;",
  "",
  -- spec EX-1 0c0564a5224819a8
  "enum Sign {",
  -- spec EX-1 c353b8b57b627d6f
  "  Neg();",
  -- spec EX-1 858ee9421e6df6f1
  "  Zero();",
  -- spec EX-1 a131203db6adee97
  "  Pos();",
  -- spec EX-1 af63f04c86020e88
  "}",
  "",
  -- spec EX-1 fc7a20997bf6f14d
  "fn sign_of(x: i32) -> result: Sign pure {",
  -- spec EX-1 345dbcf291eb8f4d
  "  doc \"Conditional value produced by returning from branches (canonical for return position).\";",
  -- spec EX-1 83f618e87f59ad76
  "  if x < 0_i32 {",
  -- spec EX-1 5215fe004f59cb06
  "    return Sign::Neg();",
  -- spec EX-1 f483f042bdb3cf72
  "  } else if x == 0_i32 {",
  -- spec EX-1 e67114d7f5b68042
  "    return Sign::Zero();",
  -- spec EX-1 48be542a864182b8
  "  } else {",
  -- spec EX-1 487a0960197c6a5a
  "    return Sign::Pos();",
  -- spec EX-1 c3b09517ceb25730
  "  }",
  -- spec EX-1 af63f04c86020e88
  "}",
  "",
  -- spec EX-1 5fb1bbf6c4b63e1c
  "fn fill_eight() -> total: u64 pure {",
  -- spec EX-1 ba59419dda5c3274
  "  doc \"A Slots window appended by place_back under a counted header invariant, then measured.\";",
  -- spec EX-1 52e844e560272068
  "  let r = slots_new::<u64, 8>();",
  -- spec EX-1 f83dbba031ebc240
  "  for (",
  -- spec EX-1 7bbbd798fa00c98f
  "    i in 0_u64..8_u64,",
  -- spec EX-1 166dd33101a8e4d9
  "    invariant h: r.len == i",
  -- spec EX-1 ecd2717debbb9e0d
  "  ) {",
  -- spec EX-1 a8a6b806dc3b2a32
  "    place_back(window: &r, value: i);",
  -- spec EX-1 c3b09517ceb25730
  "  }",
  -- spec EX-1 5681db409b53b4a1
  "  let n = r.len;",
  -- spec EX-1 f40d7895c57a2fce
  "  return n;",
  -- spec EX-1 af63f04c86020e88
  "}",
  "",
  -- spec EX-1 6f39b0d6f0b2a785
  "fn main() -> status: ExitStatus pure {",
  -- spec EX-1 138a63834dbfd6f5
  "  doc \"let-initializer match with give and a reference read through postfix access.\";",
  -- spec EX-1 7000156c4db2fb04
  "  let a = 40_i32;",
  -- spec EX-1 ec06aa8235a74d83
  "  let p = &a;",
  -- spec EX-1 cc5265fb9c37beb0
  "  let v = match p^ +checked 2_i32 {",
  -- spec EX-1 e44d321e213410aa
  "    Ok(value: w) => {",
  -- spec EX-1 fdc5173adf8394ae
  "      give w;",
  -- spec EX-1 3ac7dc7e17e3bad8
  "    }",
  -- spec EX-1 2ed4728ffe983a74
  "    Err(error: e) => {",
  -- spec EX-1 50d7df57a7412cbf
  "      let failed = exit_status(code: 1_u8);",
  -- spec EX-1 6c40f2ee9bfe7e9e
  "      return move failed;",
  -- spec EX-1 3ac7dc7e17e3bad8
  "    }",
  -- spec EX-1 c3b09517ceb25730
  "  }",
  -- spec EX-1 9a888381d30a3528
  "  let code = cvt::<i32, u8>(v);",
  -- spec EX-1 0a801cd3289188c9
  "  let success = exit_status(code: code);",
  -- spec EX-1 5b9a3e330c798694
  "  return move success;",
  -- spec EX-1 af63f04c86020e88
  "}"

]

/-- The bytes of the worked example: each line followed by its LF [EX-1]. -/
def workedExample : Bytes := bytesOf (String.join (workedExampleLines.map (· ++ "\n")))

end Kernel
