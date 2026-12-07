/-!
# The grammar as data (GRAM-1 to GRAM-5)

The grammar is the productions of every `wf-ebnf` fence of the document taken
together [GRAM-1]. Each production is written here as data, in the order the
document defines it: its name, the rule whose fence holds it, and its
right-hand side in EBNF. `lake exe syntax` reads the fences from the
document and compares them with this list production by production, so the
list and the document cannot drift apart. The productions of chapters 6, 9
and 10 (CONST-1, CONST-2, EFF-1, REL-1) are here because a program derives
by the whole grammar; their lines are marked by the parts that model those
rules (L3, L6, L7).

A terminal is a predicate over one formed token, not a token kind [GRAM-1];
`Terminals.lean` says which tokens satisfy each.
-/

namespace Kernel

-- spec GRAM-1 ee68ef17f7f3dc5c
-- spec GRAM-1 b6827a7eb1261cb3
/-- A terminal predicate of the grammar [GRAM-1]: a quoted fixed atom, which a
token satisfies when its bytes equal the atom; the sole pattern predicate
`"[0-9]+"`, one numeric-form token whose complete bytes are decimal digits;
or one of the external terminals, each a predicate over one formed token:
the four name classes of [FORM-3], the `literal` union of [FORM-5] and the
STRING form. -/
inductive Term where
  | fixed (s : String)
  | digits
  | ident
  | typeid
  | label
  | opname
  | literal
  | string
  deriving DecidableEq, Repr, Inhabited

/-- A right-hand side in EBNF: a terminal, a production reference, a
sequence, a choice, and the three repetitions `?`, `*` and `+`. A
parenthesized group is the node of its contents. -/
inductive Ebnf where
  | term (t : Term)
  | ref (name : String)
  | seq (xs : List Ebnf)
  | alt (xs : List Ebnf)
  | opt (x : Ebnf)
  | star (x : Ebnf)
  | plus (x : Ebnf)
  deriving Repr, Inhabited

namespace Ebnf

/-- A quoted fixed atom. -/
def k (s : String) : Ebnf := .term (.fixed s)

/-- A production reference. -/
def r (name : String) : Ebnf := .ref name

end Ebnf

-- spec GRAM-1 b3d1d3a822dc937b
/-- A production: its name, the rule that owns it, which is the rule whose
fence contains its unique definition [GRAM-1], and its right-hand side. -/
structure Production where
  name : String
  owner : String
  rhs : Ebnf
  deriving Repr, Inhabited

open Ebnf in
-- spec GRAM-1 ec2d66ccfd8190e3
-- spec GRAM-6 f9620e7d21788c6d
/-- Every production of the grammar, in the order of its first definition in
the document [GRAM-1]; none of them is a `while` [GRAM-6]. -/
def grammar : List Production := [
  -- spec GRAM-2 eefa4b69271b1b9d
  ⟨"program", "GRAM-2", .star (r "item")⟩,
  -- spec GRAM-2 2febf647050d5a4c
  -- spec GRAM-2 059f14e4fcb91e69
  -- spec GRAM-2 433bdca321ecba8a
  -- spec GRAM-2 af5c23223f183ecc
  -- spec GRAM-2 e74c0f4ee8ce03d0
  ⟨"item", "GRAM-2", .alt [r "alias_decl", .seq [k "public", .alt [r "fn_decl", r "struct_decl", r "enum_decl", r "interface_decl", r "binding_decl", r "const_decl"]], r "fn_decl", r "struct_decl", r "enum_decl", r "interface_decl", r "binding_decl", r "const_decl", r "heap_decl"]⟩,
  -- spec GRAM-2 565f16f1b7627f60
  ⟨"alias_decl", "GRAM-2", .seq [k "alias", .alt [.term .ident, .term .typeid], k "=", .alt [k "pkg", k "std", .term .ident], .star (.seq [k "::", .alt [.term .ident, .term .typeid]]), k ";"]⟩,
  -- spec GRAM-2 a5512aeec80a4310
  ⟨"heap_decl", "GRAM-2", .seq [k "program", k "no_heap", k ";"]⟩,
  -- spec GRAM-2 8eb2b0e700572429
  -- spec GRAM-2 34f2f2a8b92cc769
  ⟨"struct_decl", "GRAM-2", .seq [.opt (k "opaque"), .opt (.alt [k "nocopy", k "nodrop"]), k "struct", .term .typeid, .opt (r "generics"), k "{", .opt (r "doc"), .star (r "field"), .star (r "type_invariant"), k "}"]⟩,
  -- spec GRAM-2 1f9f907cb58ad108
  ⟨"field", "GRAM-2", .seq [.opt (k "public"), .opt (k "readonly"), .term .ident, k ":", r "type", k ";"]⟩,
  -- spec GRAM-2 146082d327cb6209
  ⟨"enum_decl", "GRAM-2", .seq [.opt (.alt [k "nocopy", k "nodrop"]), k "enum", .term .typeid, .opt (r "generics"), k "{", .opt (r "doc"), .star (r "variant"), k "}"]⟩,
  -- spec GRAM-2 14577cba19ad6282
  ⟨"variant", "GRAM-2", .seq [.term .typeid, k "(", .opt (r "vfield_list"), k ")", k ";"]⟩,
  -- spec GRAM-2 6e09f55fab310c68
  ⟨"vfield_list", "GRAM-2", .seq [r "vfield", .star (.seq [k ",", r "vfield"])]⟩,
  -- spec GRAM-2 6e911f367bae8664
  ⟨"vfield", "GRAM-2", .seq [.opt (k "public"), .term .ident, k ":", r "type"]⟩,
  -- spec GRAM-2 60c1c5a42de1c14e
  -- spec GRAM-2 4ab85b4ea7bfda3f
  -- spec GRAM-2 33be63670f7be798
  ⟨"fn_decl", "GRAM-2", .seq [k "fn", .term .ident, .opt (r "generics"), k "(", .opt (r "param_list"), k ")", k "->", .alt [r "result_binding", .seq [k "(", r "result_binding", .plus (.seq [k ",", r "result_binding"]), k ")"]], r "effects", .opt (k "waits"), .opt (r "contract_block"), .alt [k ";", r "doc", .seq [k "{", .opt (r "doc"), .star (r "stmt"), k "}"]]]⟩,
  -- spec GRAM-2 4846b289cb657f89
  -- spec GRAM-3 18d0bb3a898e67f0
  ⟨"result_binding", "GRAM-2", .seq [.term .ident, k ":", r "rtype"]⟩,
  -- spec GRAM-2 82a4ef0520dbb57e
  ⟨"interface_decl", "GRAM-2", .seq [k "interface", .term .typeid, .opt (r "generics"), k "{", .opt (r "doc"), .star (.seq [r "fn_sig", k ";"]), k "}"]⟩,
  -- spec GRAM-2 0c2449703028ac5d
  ⟨"binding_decl", "GRAM-2", .seq [k "binding", .term .typeid, k ":", .alt [r "pack_use", .seq [r "type_path", .opt (r "targs")]], k "{", .opt (r "doc"), .star (r "fn_bind"), k "}"]⟩,
  -- spec GRAM-2 89b1426b075812d8
  -- spec GRAM-2 125ac304fa39b007
  -- spec GRAM-2 2df2e6861e3169e5
  ⟨"fn_sig", "GRAM-2", .seq [k "fn", .term .ident, k "(", .opt (r "param_list"), k ")", k "->", .alt [r "result_binding", .seq [k "(", r "result_binding", .plus (.seq [k ",", r "result_binding"]), k ")"]], r "effects", .opt (k "waits"), .opt (r "contract_block")]⟩,
  -- spec GRAM-2 62487280d5635718
  ⟨"pack_use", "GRAM-2", .seq [.term .typeid, .opt (r "targs")]⟩,
  -- spec GRAM-2 2ba01b1564eabb3c
  ⟨"function_arg", "GRAM-2", .seq [k "fn", r "callee", .opt (.seq [k "::", r "targs"])]⟩,
  -- spec GRAM-2 8c4d9199861cedcd
  ⟨"const_decl", "GRAM-2", .seq [k "const", .term .ident, k ":", r "type", k "=", r "cvalue", k ";"]⟩,
  -- spec GRAM-2 7a768fe2b813b059
  ⟨"fn_bind", "GRAM-2", .seq [.term .ident, k "=", r "callee", .opt (.seq [k "::", r "targs"]), k ";"]⟩,
  -- spec GRAM-2 9839fb5249d52ddc
  -- spec FORM-4 2163f75a650314f4
  ⟨"doc", "GRAM-2", .seq [k "doc", .term .string, k ";"]⟩,
  -- spec GRAM-2 3e7153c1a59d5dc5
  ⟨"generics", "GRAM-2", .seq [k "<", r "gparam", .star (.seq [k ",", r "gparam"]), k ">"]⟩,
  -- spec GRAM-2 ada5b9551b624ce8
  -- spec GRAM-2 5a317ece950e5e3f
  ⟨"gparam", "GRAM-2", .alt [.seq [.term .typeid, .opt (.seq [k ":", .alt [.term .typeid, r "capability_bound"]])], .seq [k "const", .term .ident, k ":", r "type"], r "fn_sig", .seq [k "interface", .alt [r "pack_use", .seq [r "type_path", .opt (r "targs")]]]]⟩,
  -- spec GRAM-2 a4561ce8b1fb5797
  ⟨"capability_bound", "GRAM-2", .alt [k "copy", k "drop"]⟩,
  -- spec GRAM-2 f33b22da46e90f11
  ⟨"param_list", "GRAM-2", .seq [r "param", .star (.seq [k ",", r "param"])]⟩,
  -- spec GRAM-2 155ad6ddbb4c8b8d
  -- spec GRAM-3 5ab15d82c5d51a91
  ⟨"param", "GRAM-2", .seq [.term .ident, k ":", .alt [r "type", .seq [k "&", .alt [r "type", .seq [k "[", r "type", k "]"]]]]]⟩,
  -- spec GRAM-2 ed2f50561a99a5e3
  ⟨"graph_file", "GRAM-2", .seq [.star (r "package_decl"), .plus (r "module_row"), .star (r "entry_decl")]⟩,
  -- spec GRAM-2 42d6cfb3b2a05662
  ⟨"graph_segment", "GRAM-2", .star (.alt [r "package_decl", r "module_row", r "entry_decl"])⟩,
  -- spec GRAM-2 c7abf0f40c268c00
  ⟨"package_decl", "GRAM-2", .seq [k "package", .term .ident, k "=", .term .string, k ";"]⟩,
  -- spec GRAM-2 a2a53dcf9bd00ba5
  ⟨"module_row", "GRAM-2", .seq [r "module_path", k ":", k "[", .opt (.seq [r "module_path", .star (.seq [k ",", r "module_path"])]), k "]", k ";"]⟩,
  -- spec GRAM-2 232ea3becfbf1213
  ⟨"module_path", "GRAM-2", .seq [.alt [k "pkg", k "std", .term .ident], .star (.seq [k "::", .term .ident])]⟩,
  -- spec GRAM-2 2d2935d4121e0aaf
  ⟨"entry_decl", "GRAM-2", .seq [k "entry", .term .ident, k "=", r "module_path", .alt [k ";", .seq [k "{", k "no_heap", k ";", k "}"]]]⟩,
  -- spec GRAM-3 616a6403114b8bdf
  -- spec GRAM-3 010bad98e365de0e
  ⟨"type", "GRAM-3", .alt [k "i8", k "i16", k "i32", k "i64", k "u8", k "u16", k "u32", k "u64", k "f32", k "f64", k "unit", .seq [.term .typeid, .opt (r "targs")], .seq [r "type_path", .opt (r "targs")]]⟩,
  -- spec GRAM-3 e48d0bd3f4ae1882
  ⟨"type_path", "GRAM-3", .seq [.alt [k "pkg", k "std", .term .ident], k "::", .star (.seq [.term .ident, k "::"]), .term .typeid]⟩,
  -- spec GRAM-3 326f5efccfb46958
  ⟨"rtype", "GRAM-3", r "type"⟩,
  -- spec GRAM-3 bc3d34d20d190968
  ⟨"targs", "GRAM-3", .seq [k "<", r "targ", .star (.seq [k ",", r "targ"]), k ">"]⟩,
  -- spec GRAM-3 fc47c53108f6b200
  ⟨"targ", "GRAM-3", .alt [r "type", r "const", r "function_arg"]⟩,
  -- spec GRAM-4 e2d5fcb9c3a07717
  -- spec GRAM-4 ea60d8cc51520ece
  -- spec GRAM-4 1f7c8de34ef52b51
  ⟨"stmt", "GRAM-4", .alt [r "let_stmt", r "set_stmt", r "expr_stmt", r "return_stmt", r "loop_stmt", r "for_stmt", r "invariant_stmt", r "break_stmt", r "continue_stmt", r "if_stmt", r "match_stmt", r "give_stmt", r "atomic_stmt"]⟩,
  -- spec GRAM-4 1b3b983ab4d8bb00
  -- spec GRAM-4 f9928d7375a57876
  -- spec GRAM-4 31c9fc09cd64216c
  -- spec GRAM-4 61793cf5b70af7f6
  -- spec GRAM-4 64e08a43096a4a3c
  ⟨"let_stmt", "GRAM-4", .seq [k "let", .alt [.seq [.term .ident, k "=", .alt [r "ordinary_let_rhs", r "propagate_let_rhs", r "value_match", r "value_if"]], .seq [k "(", .term .ident, .plus (.seq [k ",", .term .ident]), k ")", k "=", r "call", k ";"], .seq [.alt [.term .typeid, r "type_path"], k "(", .opt (.alt [.seq [r "fieldbind_list", .opt (.seq [k ",", k ".."])], k ".."]), k ")", k "=", .opt (k "move"), r "place", k ";"]]]⟩,
  -- spec GRAM-4 1d2792628d50588c
  ⟨"if_stmt", "GRAM-4", .seq [k "if", r "expr", k "{", .star (r "stmt"), k "}", .opt (.seq [k "else", .alt [r "if_stmt", .seq [k "{", .star (r "stmt"), k "}"]]])]⟩,
  -- spec GRAM-4 102b094f601780f4
  ⟨"value_if", "GRAM-4", .seq [k "if", r "expr", k "{", .star (r "stmt"), k "}", k "else", .alt [r "value_if", .seq [k "{", .star (r "stmt"), k "}"]]]⟩,
  -- spec GRAM-4 a614eee3fa28e32c
  ⟨"ordinary_let_rhs", "GRAM-4", .seq [r "expr", k ";"]⟩,
  -- spec GRAM-4 367503ed93235c5e
  ⟨"propagate_let_rhs", "GRAM-4", .seq [k "propagate", r "expr", k ";"]⟩,
  -- spec GRAM-4 abb006370c9a1567
  ⟨"set_stmt", "GRAM-4", .seq [k "set", r "place", k "=", r "expr", k ";"]⟩,
  -- spec GRAM-4 a91cf5797cbb7491
  ⟨"expr_stmt", "GRAM-4", .seq [r "call", k ";"]⟩,
  -- spec GRAM-4 c9048c699b172a5d
  ⟨"return_stmt", "GRAM-4", .seq [k "return", r "expr", .star (.seq [k ",", r "expr"]), k ";"]⟩,
  -- spec GRAM-4 377cdde2162a1534
  -- spec GRAM-4 f0c5999704d47c3f
  ⟨"loop_stmt", "GRAM-4", .seq [k "loop", .opt (.term .label), .opt (.seq [k "(", r "header_invariant", .star (.seq [k ",", r "header_invariant"]), k ")"]), k "{", .star (r "stmt"), k "}"]⟩,
  -- spec GRAM-4 6ee4560e991cd2a9
  -- spec GRAM-4 f0c5999704d47c3f
  ⟨"for_stmt", "GRAM-4", .seq [k "for", .opt (.term .label), k "(", r "for_binding", .star (.seq [k ",", r "header_invariant"]), .opt (.seq [k ",", r "apart_clause"]), k ")", k "{", .star (r "stmt"), k "}"]⟩,
  -- spec GRAM-4 0462d51e954c9416
  ⟨"for_binding", "GRAM-4", .seq [.term .ident, k "in", r "atom", k "..", r "atom"]⟩,
  -- spec GRAM-4 ce987551e18cff81
  ⟨"proof_use", "GRAM-4", .seq [k "use", .opt (.seq [.alt [.term .digits, .term .ident], k "times"]), r "use_premise", k ";"]⟩,
  -- spec GRAM-4 ea005b6d44a528da
  ⟨"use_premise", "GRAM-4", .alt [.seq [.term .ident, .opt (.seq [k "(", r "atom_list", k ")"])], .seq [k "(", r "affine_expr", r "compare_op", r "affine_expr", k ")"]]⟩,
  -- spec GRAM-4 55f1d9e8a8cf71f5
  ⟨"break_stmt", "GRAM-4", .seq [k "break", .opt (.term .label), k ";"]⟩,
  -- spec GRAM-4 dccff615ca049f81
  ⟨"continue_stmt", "GRAM-4", .seq [k "continue", .opt (.term .label), k ";"]⟩,
  -- spec GRAM-4 ecbdaf89e28baa21
  ⟨"give_stmt", "GRAM-4", .seq [k "give", r "expr", k ";"]⟩,
  -- spec GRAM-4 1a819cb68024a651
  -- spec GRAM-4 f0c5999704d47c3f
  ⟨"atomic_stmt", "GRAM-4", .seq [k "atomic", .term .ident, k "=", k "&", r "place", .star (.seq [k ",", .term .ident, k "=", k "&", r "place"]), .opt (.seq [k "when", r "expr"]), k "{", .star (r "stmt"), k "}"]⟩,
  -- spec GRAM-4 e876ad3f20735251
  ⟨"match_stmt", "GRAM-4", .seq [k "match", r "expr", k "{", .plus (r "arm"), k "}"]⟩,
  -- spec GRAM-4 6d4baf9c031e8ae4
  ⟨"value_match", "GRAM-4", .seq [k "match", r "expr", k "{", .plus (r "arm"), k "}"]⟩,
  -- spec GRAM-4 dd085985a1bd1dca
  -- spec GRAM-4 05c90a72ed8e38b5
  ⟨"arm", "GRAM-4", .seq [.alt [.seq [.term .typeid, k "(", .opt (.alt [.seq [r "fieldbind_list", .opt (.seq [k ",", k ".."])], k ".."]), k ")"], .term .literal, .term .ident, k "else"], k "=>", k "{", .star (r "stmt"), k "}"]⟩,
  -- spec GRAM-4 ae7ae89960a13a8b
  ⟨"fieldbind_list", "GRAM-4", .seq [r "fieldbind", .star (.seq [k ",", r "fieldbind"])]⟩,
  -- spec GRAM-4 dcbd7e6e7a424193
  ⟨"fieldbind", "GRAM-4", .seq [.term .ident, k ":", .term .ident]⟩,
  -- spec GRAM-4 d15799abdf5b3d1d
  ⟨"apart_clause", "GRAM-4", .seq [k "apart", k "(", .term .ident, k ",", .term .ident, k ")", k "{", .star (r "proof_use"), k "}"]⟩,
  -- spec GRAM-5 96b72de9a289bc98
  ⟨"expr", "GRAM-5", .alt [.seq [r "atom", .opt (r "infix_tail")], r "call", r "truth_apply"]⟩,
  -- spec GRAM-5 2d79c6dbb117a9d4
  ⟨"infix_tail", "GRAM-5", .seq [.alt [r "infix_op", r "compare_op"], r "atom"]⟩,
  -- spec GRAM-5 4b05d1e13ff58c77
  ⟨"truth_apply", "GRAM-5", .seq [r "truth_row", k "(", r "atom", .opt (.seq [k ",", r "atom"]), k ")"]⟩,
  -- spec GRAM-5 3c3f225f76b1c08b
  -- spec GRAM-5 7f0ecf45b6cbc706
  -- spec GRAM-5 710f4a218925b785
  -- spec GRAM-5 bfc4c4543e97b328
  -- spec GRAM-5 cf0b87c4e965c4ba
  ⟨"infix_op", "GRAM-5", .alt [k "+", k "+wrap", k "+defined", k "+checked", k "+sat", k "-", k "-wrap", k "-defined", k "-checked", k "-sat", k "*", k "*wrap", k "*defined", k "*checked", k "*sat", k "/", k "/defined", k "/checked", k "%", k "%defined", k "%checked"]⟩,
  -- spec GRAM-5 ef8657ec7b8bd511
  -- spec GRAM-6 342549758e94ef89
  ⟨"compare_op", "GRAM-5", .alt [k "==", k "!=", k "<", k "<=", k ">", k ">="]⟩,
  -- spec GRAM-5 e79cfb23ed89bd34
  ⟨"atom", "GRAM-5", .alt [.term .literal, .seq [k "move", r "place"], r "place", r "borrow_expr"]⟩,
  -- spec GRAM-5 59341df70b21cda7
  ⟨"call", "GRAM-5", .seq [.opt (.alt [k "musttail", k "spawn"]), r "callee", .opt (.seq [k "::", r "targs"]), k "(", .opt (.alt [r "atom_list", r "fieldinit_list"]), k ")"]⟩,
  -- spec GRAM-5 aad310ce5a597312
  -- spec GRAM-5 3580b76d096ba20a
  ⟨"callee", "GRAM-5", .alt [.term .opname, .seq [.term .ident, .opt (.seq [k "::", r "callee_path"])], .seq [.alt [k "pkg", k "std"], k "::", r "callee_path"], .seq [r "pack_use", .opt (.seq [k "::", .alt [.term .ident, .term .typeid]])]]⟩,
  -- spec GRAM-5 30c2aa98540ed97d
  ⟨"callee_path", "GRAM-5", .alt [.seq [.term .ident, .opt (.seq [k "::", r "callee_path"])], .seq [r "pack_use", .opt (.seq [k "::", .alt [.term .ident, .term .typeid]])]]⟩,
  -- spec GRAM-5 116c62d1ea9d440e
  ⟨"fieldinit_list", "GRAM-5", .seq [r "fieldinit", .star (.seq [k ",", r "fieldinit"])]⟩,
  -- spec GRAM-5 b19d6b2cdfd31b55
  ⟨"fieldinit", "GRAM-5", .seq [.term .ident, k ":", r "atom"]⟩,
  -- spec GRAM-5 4a6648118a715166
  ⟨"borrow_expr", "GRAM-5", .seq [k "&", r "place"]⟩,
  -- spec GRAM-5 cf90b3b46d7ed69f
  ⟨"atom_list", "GRAM-5", .seq [r "atom", .star (.seq [k ",", r "atom"])]⟩,
  -- spec GRAM-5 90dd8f7117070e81
  ⟨"place", "GRAM-5", .seq [r "pbase", .star (r "psuffix")]⟩,
  -- spec GRAM-5 c1abce14ecb76af5
  ⟨"pbase", "GRAM-5", .alt [.term .ident, .seq [k "entry", k "(", .term .ident, .star (r "psuffix"), k ")"]]⟩,
  -- spec GRAM-5 8e3f7d4ce1ba3460
  -- spec GRAM-5 b52a71ff4392fd94
  -- spec GRAM-5 a5dc33705054823f
  ⟨"psuffix", "GRAM-5", .alt [.seq [k ".", .term .ident], .seq [k ".", .term .typeid, k ".", .term .ident], .seq [k "[", r "atom", .opt (r "range_tail"), k "]"], k "^"]⟩,
  -- spec GRAM-5 65cc6c30d10078db
  ⟨"range_tail", "GRAM-5", .seq [k "..", r "atom"]⟩,
  ⟨"const", "CONST-1", .seq [.alt [.term .digits, .term .ident], .opt (.seq [r "infix_op", .alt [.term .digits, .term .ident]])]⟩,
  ⟨"cvalue", "CONST-2", .alt [.term .literal, .term .string, .term .ident, .seq [k "[", r "cvalue", .star (.seq [k ",", r "cvalue"]), k "]"], .seq [.alt [.term .typeid, r "type_path"], .opt (r "targs"), .opt (.seq [k "::", .term .typeid]), k "(", .opt (.seq [.term .ident, k ":", r "cvalue", .star (.seq [k ",", .term .ident, k ":", r "cvalue"])]), k ")"]]⟩,
  ⟨"effects", "EFF-1", .alt [k "pure", .seq [r "effect", .star (.seq [k ",", r "effect"])]]⟩,
  ⟨"effect", "EFF-1", .alt [.seq [k "reads", k "(", r "effect_path", k ")"], .seq [k "writes", k "(", r "effect_path", k ")"]]⟩,
  ⟨"effect_path", "EFF-1", .seq [r "epbase", .star (r "epsuffix")]⟩,
  ⟨"epbase", "EFF-1", .term .ident⟩,
  ⟨"epsuffix", "EFF-1", .alt [.seq [k ".", .term .ident], .seq [k ".", .term .typeid, k ".", .term .ident], .seq [k "[", .term .ident, .opt (r "erange"), k "]"]]⟩,
  ⟨"erange", "EFF-1", .seq [k "..", .term .ident]⟩,
  ⟨"contract_block", "REL-1", .seq [k "contract", k "{", .star (r "contract_define"), .star (r "requires_clause"), .star (r "ensures_clause"), k "}"]⟩,
  ⟨"contract_define", "REL-1", .seq [k "define", .term .ident, k "=", r "relation", k ";"]⟩,
  ⟨"requires_clause", "REL-1", .seq [k "requires", .alt [r "relation", r "range_clause"], k ";"]⟩,
  ⟨"ensures_clause", "REL-1", .seq [k "ensures", .opt (.seq [k "when", r "result_route", k ":"]), .alt [r "relation", r "range_clause"], k ";"]⟩,
  ⟨"result_route", "REL-1", .seq [.opt (.seq [.term .ident, k "is"]), .term .typeid, k "(", r "fieldbind", .star (.seq [k ",", r "fieldbind"]), k ")"]⟩,
  ⟨"type_invariant", "REL-1", .seq [k "invariant", .alt [.seq [.term .ident, k "(", .term .ident, k ")", k ":", r "relation"], .seq [k "(", .term .ident, k ")", k ":", r "range_clause"]], k ";"]⟩,
  ⟨"header_invariant", "REL-1", .seq [k "invariant", .alt [.seq [.term .ident, k ":", r "relation"], r "range_clause"]]⟩,
  ⟨"invariant_stmt", "REL-1", .seq [k "invariant", .term .ident, k ":", r "relation", .alt [k ";", .seq [k "{", .plus (r "proof_use"), k "}"]]]⟩,
  ⟨"relation", "REL-1", .alt [r "truth_call", .seq [r "affine_expr", .opt (.alt [.seq [r "clause_op", r "affine_expr"], .seq [k "is", .opt (k "not"), .term .typeid], k "unchanged"])]]⟩,
  ⟨"truth_call", "REL-1", .seq [r "truth_row", k "(", r "relation", .opt (.seq [k ",", r "relation"]), k ")"]⟩,
  ⟨"truth_row", "REL-1", .alt [k "band", k "bor", k "bxor", k "bnot"]⟩,
  ⟨"clause_op", "REL-1", .alt [k "==", k "!=", k "<", k "<=", k ">", k ">=", k "+defined", k "-defined", k "*defined", k "/defined", k "%defined"]⟩,
  ⟨"range_clause", "REL-1", .seq [k "forall", .term .ident, k "(", r "range_binder", .star (.seq [k ",", r "range_binder"]), k ")", .opt (.seq [k "when", r "relation", .star (.seq [k ",", r "relation"])]), k ":", r "relation", .star (.seq [k ",", r "relation"])]⟩,
  ⟨"range_binder", "REL-1", .seq [.term .ident, k "in", r "affine_expr", k "..", r "affine_expr"]⟩,
  ⟨"affine_expr", "REL-1", .seq [r "affine_term", .star (.seq [r "affine_add_op", r "affine_term"])]⟩,
  ⟨"affine_term", "REL-1", .seq [r "affine_factor", .opt (.seq [k "*", r "affine_factor"])]⟩,
  ⟨"affine_factor", "REL-1", .alt [r "atom", r "call", .seq [k "(", r "affine_expr", k ")"]]⟩,
  ⟨"affine_add_op", "REL-1", .alt [k "+", k "-"]⟩

]

/-- The production of a name. -/
def production? (name : String) : Option Production :=
  grammar.find? (·.name == name)

mutual
/-- The fixed atoms a right-hand side writes, in order of occurrence. -/
def Ebnf.atoms : Ebnf → List String
  | .term (.fixed s) => [s]
  | .term _ => []
  | .ref _ => []
  | .seq xs => Ebnf.atomsList xs
  | .alt xs => Ebnf.atomsList xs
  | .opt x => Ebnf.atoms x
  | .star x => Ebnf.atoms x
  | .plus x => Ebnf.atoms x

/-- The fixed atoms of a list of right-hand sides. -/
def Ebnf.atomsList : List Ebnf → List String
  | [] => []
  | x :: xs => Ebnf.atoms x ++ Ebnf.atomsList xs
end

/-- Each distinct fixed atom of the complete grammar, in order of first
occurrence. -/
def fixedAtoms : List String :=
  (grammar.foldl (fun acc p => acc ++ p.rhs.atoms) []).foldl
    (fun acc s => if acc.contains s then acc else acc ++ [s]) []

end Kernel
