import Fixtures.Chapter6Testing

/-!
# Probes of typing and its view for #1059

The guards below state what the model gives with two repairs tried by
#1059's research: typing keys a local by its scope as well, so two match
arms may bind one spelling, and a function whose body has no statements has
its view filled by typing too. The last guard states what the model still
gives: the typed view leaves out a value the body evaluates without binding
it.
-/

namespace Kernel.Modules.Fixtures.TypingProbes

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

/-- `enum E { A(a: u8); B(b: u16); }`, `fn take(x: argTy)` and `main`, which
binds `e = E::B(b: 1_u16)` and matches it, arm A binding `a` as `v` and arm B
binding `b` as `w`; arm B passes `w` to `take`. -/
def arms (w argTy : String) : Program :=
  constructed
    [.decl { kind := .enum, name := "E", variants := ["A", "B"], site := cat 10 15,
             fields := [{ name := "a", ty := tyP "u8", variant := some "A", site := cat 16 18 },
                        { name := "b", ty := tyP "u16", variant := some "B", site := cat 19 21 }] },
     unitGeneric "take" [] 300 [] [{ name := "x", ty := tyP argTy }],
     mainWith
       [stmt (.letE "e" (.call (callW (here "E") (cat 800 815) [("b", lit "1" "u16" (cat 805 810))]
           (member := some "B")))) (cat 800 816),
        stmt (.matchS (.atom (rd "e" (cat 820 821))) [
          { head := .variant "A" [("a", "v")] false, inner := 0, site := cat 822 830 },
          { head := .variant "B" [("b", w)] false, inner := 1, site := cat 831 840 }]) (cat 820 841),
        stmt (.call (callW (here "take") (cat 850 860) [("x", rd w (cat 855 856))])) (cat 850 861) [1]]]

/-- `main`'s scope in a constructed program. -/
def mainScope (p : Program) : Option NameScope := do
  let m ← p.unitModules.head?
  let (f, d) ← (moduleDecls p m).find? (·.2.name == "main")
  pure (NameScope.of fixtureParams l3Fixture p m f d)

/-- `main`'s typing: its rejections and the context its body ends in. -/
def mainTyping (p : Program) : Option (List Staged × TCtx) :=
  (mainScope p).map fun sc => typeDecl sc (Inventory.ofProgram fixtureParams l3Fixture p)

-- Control: arm B's binder of its own spelling takes its field's `u16`, so
-- `take(x: u16)` admits it and `take(x: u8)` does not [TYPE-5].
#guard accepted (arms "w" "u16")
#guard rejectsBy (arms "w" "u8") "TYPE-5"
-- Both arms binding `v`: TYPE-6 admits it, since each arm's binders belong to
-- its own block, and arm B's `v` takes its own field's `u16` [TYPE-5].
#guard accepted (arms "v" "u16")
#guard rejectsBy (arms "v" "u8") "TYPE-5"
-- The two locals `v` of `main` in `arms "v" "u16"` have the keys of their
-- arms' blocks, each with its own field's type.
#guard match mainScope (arms "v" "u16"), mainTyping (arms "v" "u16") with
  | some sc, some (staged, cx) =>
    staged.isEmpty &&
    (recordLocalFaults fixtureParams l3Fixture ((Kernel.Modules.inventory sc.p sc.m).map Prod.snd) sc.d).isEmpty &&
    (type6Inventory fixtureParams l3Fixture sc.p sc.m).isEmpty &&
    (cx.locals.filter (·.1.1 == "v")).map (fun x => (x.1.2, x.2.mt.text)) ==
      [((some 1, ScopeKey.block [0]), "u8"), ((some 1, ScopeKey.block [1]), "u16")]
  | _, _ => false

/-- `fn f() -> r: unit pure` with a body of no statements, and a call written
into its view. -/
def leftover : Program :=
  constructed [.decl { kind := .func, name := "f", body := true, site := cat 100 101,
                       header := { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] },
                       calls := [{ callee := .op .other [], site := cat 102 103 }] },
               mainWith []]

-- No statement of `f` writes a call, and its typed view holds none.
#guard match derivedDecl leftover constructedFile "f" with
  | some d => d.writtenCalls.isEmpty && d.calls.isEmpty
  | none => false

/-- `fn keep(x: u64) -> r: unit pure`, its body `body`. -/
def keep (body : List StmtW) : Program :=
  let sig : Sig := { params := [{ name := "x", ty := tyP "u64" }], results := [{ name := "r", ty := tyP "unit" }],
                    row := [.lit "pure"] }
  constructed [.decl (fnView "keep" sig body (cat 100 101)), mainWith []]

def u64Ref : TyRef := Kernel.Ty.toTyRef 0 Kernel.Ty.u64

-- The parameter's `u64` is a value type of `keep` (`fnPlaces`); the typed view
-- holds it whether or not the body has a statement.
#guard match derivedDecl (keep [stmt (.ret [.atom (lit "unit" "" (cat 110 114))]) (cat 105 115)])
    constructedFile "keep" with
  | some d => d.types.contains u64Ref
  | none => false
#guard match derivedDecl (keep []) constructedFile "keep" with
  | some d => d.types.contains u64Ref
  | none => false

-- `one()`'s `u64` result is in `main`'s typed view when bound and not when the
-- statement only evaluates and releases it, though `ValueType` holds it.
#guard match derivedDecl (typed [stmt (.letE "y" (.call (callW (here "one") (cat 805 810)))) (cat 800 811)])
    constructedFile "main" with
  | some d => d.types.contains u64Ref
  | none => false
#guard match derivedDecl (typed [stmt (.call (callW (here "one") (cat 805 810))) (cat 800 811)])
    constructedFile "main" with
  | some d => !d.types.contains u64Ref
  | none => false

end Kernel.Modules.Fixtures.TypingProbes
