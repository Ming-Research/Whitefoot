import Fixtures.Views

namespace Kernel.Modules.Fixtures.Views

open Kernel.L3
open Chapter6Testing

/-! ## Calls of one instance, and a result at the same capacity

The request reader expands the written call and substitutes in the
argument tree. The record reader substitutes in the prefix stream. -/

private theorem requests {l3 : L3Params} {p : Program} {i : L3.Instance} {s : Site} {key : Inst}
    (found : (written l3 p i).any (fun x => decide (x = (s, key))) = true) :
    ∃ j, Requests fixtureParams l3 p i j s ∧ key = encoding.pack j := by
  obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp found
  have mem : (s, key) ∈ written l3 p i := of_decide_eq_true eq ▸ hx
  obtain ⟨⟨t, j⟩, hj, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨j, (Discovery.mem_edges FullArguments.reads).mp hj, rfl⟩

private def f5 : L3.Instance := ⟨.decl bundleModule "f", [.constant (.lit 5)]⟩
private def g6 : Inst := ⟨.decl bundleModule "g", [[.const 6]], []⟩
private def nestedKey : Inst :=
  ⟨.decl bundleModule "outer", [], [⟨.decl bundleModule "inner", [], [g6]⟩]⟩

private def arithmeticItems : List ItemView :=
  let cb : Generic := { name := "work", kind := "fn", fnSig := some unitSig }
  let inc := cOp (.name "n") "+" (.num 1)
  [structOf "Hidden" [("x", tyP "u8")] 5,
   unitGeneric "g" [nU64] 30,
   unitGeneric "inner" [cb] 60,
   unitGeneric "outer" [cb] 90,
   unitGeneric "f" [nU64] 120
     [callStmt "g" [inc] 122,
      callStmt "outer" [[.fnArg (here "inner") 1, .fnArg (here "g") 1] ++ inc] 128,
      callStmt "slots_new" [tyN "Hidden", inc] 134],
   unitGeneric "main" [] 150
     [callStmt "f" [cTerm (.num 5)] 152, callStmt "g" [cTerm (.num 6)] 158,
      callStmt "slots_new" [tyN "Hidden", cTerm (.num 4)] 164]]

private def arithmetic := program arithmeticItems

-- Expansion is defined by well-founded recursion. Use its equations
-- when evaluating a verdict that visits a source call.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
example : ∃ sel, ModulesPass fixtureParams l3Fixture sel arithmetic bound := by
  apply passes (items := arithmeticItems) rfl (by decide +kernel) rfl
  cbv

set_option maxHeartbeats 1200000 in
example : ∃ j, Requests fixtureParams l3Fixture arithmetic f5 j (cat 122 127) ∧
    g6 = encoding.pack j := requests (by cbv)

set_option maxHeartbeats 1200000 in
example : ∃ j, Requests fixtureParams l3Fixture arithmetic f5 j (cat 128 133) ∧
    nestedKey = encoding.pack j := requests (by cbv)

-- In main the only written Hidden is the actual of slots_new. The
-- prelude result carries it below Slots, with a full demand at that site.
example : ∃ a, Needed fixtureParams l3Fixture arithmetic entry a ∧ typePart a = some hidden := by
  have found : (Discovery.direct FullArguments.read fixtureParams l3Fixture arithmetic (root entry)).any
      (fun d => decide (d.request = cat 164 169 ∧ d.scope.m = bundleModule ∧
        d.scope.d.name = "Hidden") && d.args.isEmpty) = true := by decide +kernel
  obtain ⟨d, hd, ok⟩ := List.any_eq_true.mp found
  have req := requested_iff.mpr (.inl ((Discovery.mem_direct FullArguments.reads).mp hd))
  refine ⟨d.term, ⟨root entry, d, .refl _, req, rfl⟩, ?_⟩
  obtain ⟨same, empty⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, m, n⟩ := of_decide_eq_true same
  unfold NominalDemand.term
  rw [m, n, List.isEmpty_iff.mp empty]
  rfl

-- The same call site must retain its target, including a callback's own
-- function actual. The operation slots_new supplies a type but no instance.
#guard written l3Fixture arithmetic (root entry) ==
  [(cat 152 157, encoding.pack f5), (cat 158 163, g6)]
#guard recorded l3Fixture arithmetic (root entry) == written l3Fixture arithmetic (root entry)
#guard (recorded l3Fixture arithmetic f5).contains (cat 122 127, g6)
#guard (recorded l3Fixture arithmetic f5).contains (cat 128 133, nestedKey)
#guard (typesOf (arithmetic.typed fixtureParams l3Fixture) (encoding.pack (root entry))).contains
  ((Ty.prelude "Slots" [hidden] [.lit 4]).toTyRef 0)
#guard (typesOf (arithmetic.typed fixtureParams l3Fixture) (encoding.pack f5)).contains
  ((Ty.prelude "Slots" [hidden] [.lit 6]).toTyRef 0)

-- Prefix arithmetic composes at any depth. The earlier type slot,
-- the sibling argument and the parameter in an inserted stream survive.
#guard substTy [[.param 1], [.const 5]]
  [.head "Outer" 3, .param 0, .head "const *" 2, .head "const +" 2, .param 1,
   .const 1, .const 2, .const 9] == [.head "Outer" 3, .param 1, .const 12, .const 9]
#guard substTy [[.const 7]] [.head "Pair" 2, .param 0, .const 3] ==
  [.head "Pair" 2, .const 7, .const 3]
#guard substTy [[.head "const +" 2, .const 1, .const 2]] [.param 0, .param 1] ==
  [.head "const +" 2, .const 1, .const 2, .param 1]
#guard [("const /", 7, 0), ("const %", 7, 0), ("const -", 1, 2),
        ("const +", 2 ^ 64 - 1, 1), ("const *", 2 ^ 64, 0), ("const +.wrap", 5, 1)].all
  (fun (op, a, b) => substTy [[.const a]] [.head op 2, .param 0, .const b, .const 8] ==
    [.head op 2, .const a, .const b, .const 8])

end Kernel.Modules.Fixtures.Views
