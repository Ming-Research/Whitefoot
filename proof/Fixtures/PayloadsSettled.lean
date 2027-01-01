import Whitefoot.DescribeProof.Expressions.PlaceCuts
import Whitefoot.ReadProgram.Parallel.Defs
import Fixtures.ProgramSource

/-! # Where a payload step's variant is settled before its place is used [REF-1]

An arm that binds a payload gives the variant and then reads the payload, on one edge. So no
cut before the arm has the variant, though a later act of the edge goes to the place. -/

namespace PayloadsSettledTesting

open Kernel Kernel.DescribeProof Kernel.FormsProof Kernel.ReadProgram Kernel.ReadProgram.Fixtures

/-- What `PayloadsSettledOn` would say of every later use of the place, with an arm between
allowed. -/
def SettledFor {R : Reader} {src : SourceProgram} (rd : ActReads (R.setting src)) (W : EdgeSource (R.setting src)) :
    Prop :=
  ∀ {name fuel p acts at_ before later after st00}, placeActs rd name fuel p = some (acts, at_) →
    W.edge st00 (before ++ (acts ++ later) ++ after) →
      ∀ {base front u g tail}, (⟨base, at_.path⟩ : ActPath) ∈ at_.paths → at_.path = front ++ .payload u g :: tail →
        (∃ act ∈ later, ∃ more, act.place? = some ⟨base, at_.path ++ more⟩) →
          ∃ l1 act l2 more done rest, later = l1 ++ act :: l2 ∧ act.place? = some ⟨base, at_.path ++ more⟩ ∧
            before ++ acts = done ++ rest ∧
              (⟨base, at_.path ++ more⟩ : ActPath).settled front.length (before ++ (acts ++ l1)) = done ∧
                EmptiesAll rd.names rest

/-- It fails of each edge that says a variant and then reads its payload. -/
theorem not_at_an_arm {R : Reader} {src : SourceProgram} {W : EdgeSource (R.setting src)}
    {rd : ActReads (R.setting src)} {name n r u g s site : String} {arms : List ArmPattern} {k fuel : Nat} {p : Tree}
    {st : State (R.setting src)} {after : List (Act (R.setting src))}
    (found : placeActs rd name fuel p = some ([], { root := some r, path := [.payload u g] }))
    (edge : W.edge st ([.arm s arms k site, .read n r [.payload u g]] ++ after)) :
    ¬ SettledFor rd W := by
  intro settles
  obtain ⟨l1, act, l2, more, done, rest, eq, place, cut, cutIs, _⟩ :=
    settles (before := []) (acts := []) (later := [.arm s arms k site, .read n r [.payload u g]]) (after := after)
      found edge (base := .root r) (front := []) (u := u) (g := g) (tail := [])
      (by simp [PlaceAt.paths]) rfl ⟨.read n r [.payload u g], by simp, [], rfl⟩
  have none_ : done = [] := (List.append_eq_nil_iff.1 cut.symm).1
  subst none_
  cases l1 with
  | nil =>
    obtain ⟨rfl, _⟩ := List.cons.inj eq
    cases place
  | cons first l1 =>
    obtain ⟨rfl, _⟩ := List.cons.inj eq
    obtain ⟨left, whole, quiet⟩ := settled_split
      (⟨.root r, [.payload u g] ++ more⟩ : ActPath) 0 (Act.arm s arms k site :: l1)
    have all : left = Act.arm s arms k site :: l1 := by
      have same : (⟨.root r, [.payload u g] ++ more⟩ : ActPath).settled 0 (Act.arm s arms k site :: l1) = [] := cutIs
      rw [same] at whole
      exact whole.symm
    have no := (quiet (.arm s arms k site) (by rw [all]; exact List.mem_cons_self)).2
    cases no

/-- Nor is the place in use there, since the arm comes first. -/
theorem not_used_at_an_arm {σ : StateSetting} {n r u g s site : String} {arms : List ArmPattern} {k : Nat} :
    ¬ (⟨.root r, [.payload u g]⟩ : ActPath).UsedIn ([.arm s arms k site, .read n r [.payload u g]] : List (Act σ)) := by
  rintro ⟨between, act, after, more, eq, quiet, place⟩
  cases between with
  | nil =>
    obtain ⟨rfl, _⟩ := List.cons.inj eq
    cases place
  | cons first between =>
    obtain ⟨rfl, _⟩ := List.cons.inj eq
    exact absurd (quiet _ List.mem_cons_self) (by simp [Act.opensPayload])

/-- The base of a run is in use before the run's endpoints are made, as the act that forms
the run comes after them. -/
theorem used_past_endpoints {σ : StateSetting} {n length r u g x y : String} {lo hi : Owned} {ty tx : σ.Ty}
    {selector : Capture} {extent : Term} :
    (⟨.root r, [.payload u g]⟩ : ActPath).UsedIn
      ([.lit x lo tx, .lit y hi tx, .formRange n length r [.payload u g] ty selector extent] : List (Act σ)) :=
  ActPath.UsedIn.after (first := [.lit x lo tx, .lit y hi tx]) (fun a mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rfl) (ActPath.UsedIn.head rfl)

def program : SourceProgram :=
  bundle ("enum Choice {\n  Missing();\n  Taken(amount: u64, spare: u64);\n}\n\n" ++
    "fn of(c: Choice) -> result: u64 pure {\n" ++
    "  match c {\n    Missing() => {\n    }\n    Taken(amount: a, spare: b) => {\n      let k = a^;\n    }\n  }\n" ++
    "  return 0_u64;\n}\n\n" ++
    "fn main() -> result: unit pure {\n  let c = Taken(amount: 1_u64, spare: 2_u64);\n  let r = of(c: c);\n" ++
    "  return unit;\n}\n")

-- The edge into the arm is such an edge: the variant first, then the two payloads of `c`.
#eval show IO Unit from do
  let b := builtOf given program
  let prm := rowInputs b (outerOf b) (selectedOf b)
  let some f := b.source.fns.find? (·.name != "main") | throw <| IO.userError "no function"
  let c := soloCode prm b.source f [.statement [0] [1]]
  let edges := siteEdges c (siteStatesOf c (siteDerivationFor b.source c))
  let uses := edges.filterMap fun (_, _, acts) =>
    let past := acts.dropWhile fun a => !(a matches .arm ..)
    let fields := past.filterMap fun a => a.place?.bind fun p => match p.path with
      | [.payload "Taken" field] => some field
      | _ => none
    if fields.isEmpty then none else some fields
  unless uses.contains ["amount", "spare"] do
    throw <| IO.userError s!"payloads read after an arm: {uses}"

end PayloadsSettledTesting
