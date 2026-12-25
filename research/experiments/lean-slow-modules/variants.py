"""Writes candidate versions of the slow steps beside the originals, as
`proof/Scratch/<Name>.lean`, for timing them against each other."""
import os, re, sys

os.chdir("proof")
os.makedirs("Scratch", exist_ok=True)

def variant(source, name, edits):
    text = open(source).read()
    for old, new in edits:
        if old not in text:
            sys.exit(f"{name}: {old!r} is not in {source}")
        text = text.replace(old, new)
    open(f"Scratch/{name}.lean", "w").write(text)

start = "private theorem parse_of {lines"
read = open("Whitefoot/Prelude/ReadProof.lean").read()
old = read[read.index(start):read.index("/-- The recognizer's tree of the fence")]
new = '''private def parseWith {α ε ε' : Type} (form : α → Except ε (List Tok))
    (tree : List Tok → Except ε' Tree) (x : α) : Option Tree := do
  let ts ← (form x).toOption
  (tree ts).toOption

private theorem parseWith_eq {α ε ε' : Type} {form : α → Except ε (List Tok)}
    {tree : List Tok → Except ε' Tree} {x : α} {ts : List Tok} {t : Tree}
    (forms : form x = .ok ts) (trees : tree ts = .ok t) : parseWith form tree x = some t := by
  unfold parseWith
  rw [forms]
  simp only [Except.toOption, Option.bind_eq_bind, Option.bind_some, trees]

private theorem parse_of {lines : List String} {bs : Bytes} {ts : List Tok} {t : Tree}
    (bytes : bytesOf ("\\n".intercalate lines) = bs) (forms : formSegment 0 bs = .ok ts)
    (tree : derive "program" ts = .ok t) : parseFence lines = some t :=
  have split : parseFence lines =
      parseWith (formSegment 0) (derive "program") (bytesOf ("\\n".intercalate lines)) := rfl
  split.trans (bytes ▸ parseWith_eq (bytes.symm ▸ forms) tree)

'''
variant("Whitefoot/Prelude/ReadProof.lean", "ReadProof", [(old, new)])

inventory = "Whitefoot/TypeProof/InputQuestionInventory.lean"
text = open(inventory).read()
a = text.index("theorem supplyingArgument_eq")
b = text.index("theorem partSupply_eq")
new = '''private theorem supplyingArgument_congr {inv inv' : Inventory} {S S' : PlaceTable}
    {args : List (Ty × Site)} {part u : Ty} {s : ValuePlace}
    (hp : placeSumIn inv S part s = placeSumIn inv' S' part s)
    (hu : placeSumIn inv S u s = placeSumIn inv' S' u s)
    (search : ∀ (needs : List Nat) (fault : Ty × ValuePlace),
      needs.findSome? (fun n => do
        let (actual, atSite) ← args[n / siteCount]?
        let dest ← ValuePlace.all[n % siteCount]?
        guard ((placeSumIn inv S actual dest).refused == some fault)
        return atSite) =
      needs.findSome? (fun n => do
        let (actual, atSite) ← args[n / siteCount]?
        let dest ← ValuePlace.all[n % siteCount]?
        guard ((placeSumIn inv' S' actual dest).refused == some fault)
        return atSite)) :
    supplyingArgument inv S args part u s = supplyingArgument inv' S' args part u s := by
  cases part with
  | param k => rfl
  | _ =>
    unfold supplyingArgument
    simp only [hp, hu, search]

theorem supplyingArgument_eq {args : List (Ty × Site)} (hargs : ∀ x ∈ args, Known key x.1)
    {part u : Ty} (hp : Known key part) (hu : Known key u) (s : ValuePlace) :
    supplyingArgument ia (placeSummaries ia) args part u s =
      supplyingArgument ib (placeSummaries ib) args part u s :=
  supplyingArgument_congr (placeSumIn_eq A hp s) (placeSumIn_eq A hu s) (needsSearch_eq A hargs)

'''
variant(inventory, "InputInventory", [(text[a:b], new)])

for source, name in [("Fixtures/ViewSources.lean", "ViewSources"), ("Fixtures/ViewShared.lean", "ViewShared")]:
    text = open(source).read()
    text = text.replace('''(by
    cbv
    all_goals simp only [resolveFnsAt] <;> cbv)''', "(by decide +kernel)")
    text = text.replace("(by cbv)", "(by decide +kernel)").replace("(by cbv)", "(by decide +kernel)")
    text = text.replace('''  unfold ExternalResults
  cbv''', '''  unfold ExternalResults
  decide +kernel''')
    open(f"Scratch/{name}.lean", "w").write(text)

open("Scratch/Cleanup.lean", "w").write('''import Fixtures.CleanupTransfer
open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyLemmas
  Probe.CleanupTransfer

def timed (label : String) (f : Unit → String) : IO Unit := do
  let a ← IO.monoMsNow
  IO.println s!"{label}: {f ()}"
  let b ← IO.monoMsNow
  IO.println s!"{label}: {b - a} ms"

def env : Env := endsBy [[0], [2], [1]] [[0], [1]]

#eval timed "facts" fun _ => toString (factsHoldB pathJudges (oneSite noAccess) besideNested env)
#eval timed "neverStuck" fun _ => toString (neverStuck besideNested env && neverStuck besideNested env.inOrder)
#eval timed "handles" fun _ => toString (handlesHoldB besideNested env)
#eval timed "finals" fun _ => toString (finalsOf besideNested env).length
#eval timed "pieces" fun _ => toString (piecesConcludeOnce besideNested env)
#eval timed "tree machines" fun _ => toString (machinesOf besideNested env).length
#eval timed "tree finals" fun _ =>
  toString ((explore besideNested env 80 (Machine.start besideNested)).map (·.length))
''')
