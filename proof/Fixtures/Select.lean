import Whitefoot.Modules.Composition

/-!
# One conforming choice of the reported rejection

`fixtureSelect` is one instance of DIAG-4's choice for the module probes
and the locality pairs, not the model of DIAG-4, which is part L14's: it
orders rejections by stage, then by the site's source ordinal and byte
span, and at one site by the place in the document of the rule each cites.
Every content difference breaks a tie, so the order is total and the choice
reads the rejections by content alone (`SelectsByContent`). `ruleOrder`
lists the rules the fixtures cite in the order `spec/next/kernel-spec.md`
defines them; `lake exe runs` checks it against the document.

The two guards below check that a module's verdict takes its rejection from
the choice and not from where a judgment stands in the list: the citation
at one node of the rule defined first, and the source order of sites within
one stage.
-/

namespace Kernel.Modules.Fixtures

open Kernel.Modules

/-- The rules the fixtures cite, in the order the draft defines them. -/
def ruleOrder : List String :=
  ["GRAM-8", "PROG-1", "PROG-2", "PROG-3", "PROG-4", "PROG-5", "MOD-1", "MOD-2", "MOD-3", "MOD-12",
    "MOD-4", "MOD-5", "MOD-13", "MOD-6", "MOD-14", "MOD-7", "MOD-15", "MOD-8", "MOD-9", "MOD-17",
    "MOD-10", "MOD-11", "MOD-16"]

def ltNats : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (a == b && ltNats as bs)

def ltStrs : List String → List String → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (a == b && ltStrs as bs)

/-- The numbers a rejection is ordered by: its stage, its site's ordinal and
bytes, its rule's place in the document, and the lengths that make the
textual key below unambiguous. -/
def natKey (ord : FileId → Nat) (x : Stage × Rejection) : List Nat :=
  [x.1.index, ord x.2.site.file, x.2.site.start, x.2.site.stop, indexOf x.2.rule ruleOrder,
    x.2.site.file.1.length, x.2.payload.length]

def strKey (x : Stage × Rejection) : List String :=
  x.2.site.file.1 ++ [x.2.site.file.2, x.2.rule] ++ x.2.payload

def before (ord : FileId → Nat) (x y : Stage × Rejection) : Bool :=
  ltNats (natKey ord x) (natKey ord y) || (natKey ord x == natKey ord y && ltStrs (strKey x) (strKey y))

/-- The least rejection in that order, the records numbered by `ord`. -/
def fixtureSelect (ord : FileId → Nat) : Select := fun l =>
  (l.foldl (fun best x =>
    match best with
    | none => some x
    | some b => if before ord x b then some x else some b) none).map (·.2)

/-- The six orders of a list of three. -/
def perms3 {α : Type} : List α → List (List α)
  | [a, b, c] => [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]
  | l => [l]

def sampleFile : FileId := ([], "sample.wf")

def sample : List (Stage × Rejection) :=
  [(.resolution, rej "MOD-5" ⟨sampleFile, 20, 30⟩ ["x"]),
   (.inventory, rej "MOD-4" ⟨sampleFile, 40, 50⟩ ["y"]),
   (.resolution, rej "MOD-5" ⟨sampleFile, 20, 30⟩ ["w"])]

-- The choice reads the rejections by content: every order of the list gives
-- one rejection, of the earliest stage, and an empty list gives none.
#guard (perms3 sample).all fun l => fixtureSelect (fun _ => 0) l == fixtureSelect (fun _ => 0) sample
#guard fixtureSelect (fun _ => 0) sample == some (rej "MOD-4" ⟨sampleFile, 40, 50⟩ ["y"])
#guard fixtureSelect (fun _ => 0) [] == none

/-- Parameters for the guards: `Box` is the one type whose own storage is on
the heap. -/
def selectParams : Params :=
  { prel := [],
    ownStorageOnHeap := fun t => t.head? == some (.head "Box" 1),
    partStep := fun _ => [],
    fuel := 16 }

/-! ## The precedence guard: one node, the rule the document defines first -/

def precedenceFile : FileId := ([], "precedence.wf")

/-- A source bundle with the heap declaration whose struct's field writes
`Box<u64>`: PROG-5 rejects at that written type. -/
def precedenceProgram : Program :=
  { host := {}, stdRoot := ["<std>"], graphs := [], main := .bundle [precedenceFile],
    records := [(precedenceFile,
      { items := [.heap ⟨precedenceFile, 0, 16⟩,
          .decl { kind := .struct, name := "Cell", site := ⟨precedenceFile, 18, 31⟩,
                  fields := [{ name := "content", site := ⟨precedenceFile, 34, 52⟩ }],
                  written := [([.head "Box" 1, .head "u64" 0], ⟨precedenceFile, 43, 51⟩)] }] })] }

/-- A stand-in for a judgment of chapter 4 that rejects at the same written
type in the semantic stage: GRAM-8 is defined before PROG-5. -/
def gram8StandIn : ModuleJudgment :=
  { stage := .semantic, judge := fun p m =>
      if p.isBundleModule m then [rej "GRAM-8" ⟨precedenceFile, 43, 51⟩ []] else [] }

/-- A stand-in that rejects at a later site of the same stage. -/
def laterStandIn : ModuleJudgment :=
  { stage := .semantic, judge := fun _ _ => [rej "MOD-17" ⟨precedenceFile, 60, 70⟩ []] }

def bundleModule : ModId := ⟨[], []⟩

-- PROG-5 rejects at the written type by itself.
#guard (moduleVerdict selectParams (fixtureSelect fun _ => 0) [] precedenceProgram bundleModule).map (·.rule) ==
  some "PROG-5"
-- With the stand-in listed after chapter 5's judgments, in either order of
-- the other chapters' judgments, the one node cites GRAM-8.
#guard (moduleVerdict selectParams (fixtureSelect fun _ => 0) [gram8StandIn, laterStandIn] precedenceProgram
  bundleModule).map (·.rule) == some "GRAM-8"
#guard (moduleVerdict selectParams (fixtureSelect fun _ => 0) [laterStandIn, gram8StandIn] precedenceProgram
  bundleModule).map (·.rule) == some "GRAM-8"

/-! ## The site-order guard: one stage, the first site in source order -/

def formsFile : FileId := ([], "forms.wf")

/-- A source bundle with one empty record, on which chapter 5 rejects
nothing. -/
def formsProgram : Program :=
  { host := {}, stdRoot := ["<std>"], graphs := [], records := [(formsFile, {})], main := .bundle [formsFile] }

/-- A MOD-6 judgment that rejects at bytes 10 and 90, its list in either
order. -/
def mod6StandIn (reversed : Bool) : ModuleJudgment :=
  { stage := .moduleForms, judge := fun _ _ =>
      let l := [rej "MOD-6" ⟨formsFile, 10, 12⟩ [], rej "MOD-6" ⟨formsFile, 90, 92⟩ []]
      if reversed then l.reverse else l }

/-- A MOD-7 judgment that rejects at byte 50. -/
def mod7StandIn : ModuleJudgment :=
  { stage := .moduleForms, judge := fun _ _ => [rej "MOD-7" ⟨formsFile, 50, 52⟩ []] }

#guard moduleVerdict selectParams (fixtureSelect fun _ => 0) [mod6StandIn false, mod7StandIn] formsProgram
  bundleModule == some (rej "MOD-6" ⟨formsFile, 10, 12⟩ [])
#guard moduleVerdict selectParams (fixtureSelect fun _ => 0) [mod6StandIn true, mod7StandIn] formsProgram
  bundleModule == some (rej "MOD-6" ⟨formsFile, 10, 12⟩ [])
#guard moduleVerdict selectParams (fixtureSelect fun _ => 0) [mod7StandIn, mod6StandIn false] formsProgram
  bundleModule == some (rej "MOD-6" ⟨formsFile, 10, 12⟩ [])

end Kernel.Modules.Fixtures
