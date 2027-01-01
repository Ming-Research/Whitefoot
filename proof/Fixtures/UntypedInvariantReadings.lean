import Fixtures.DeclaredPlaces
import Fixtures.StateReadings
import Whitefoot.StateReading
import Whitefoot.RelProofs

/-!
# Invariants read at the program's types, and at none

`HeadersRead` and `LocalsRead` say that a loop's header has the invariants it
writes, and an invariant statement the relation it writes, each measure read
by the types the program gives the names in scope there. A program below has
both. The fixtures' own reading of it, which finds the types in its own way,
meets the two conditions. The same reading with no name's type known meets
neither: it takes `values^.len` of an `Array` as a field, which is no value.
-/

namespace Kernel.UntypedInvariantReadings

open Fixture

/-! ## The conditions, decided for comparisons -/

section Decided

variable {σ : StateSetting}

def sameRel : Rel → Rel → Bool
  | .cmp o a b, .cmp p c d => o == p && a.beq c && b.beq d
  | _, _ => false

theorem sameRel_eq {r s : Rel} (h : sameRel r s = true) : r = s := by
  unfold sameRel at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, ha⟩, hb⟩ := h
    rw [rel_term_beq_eq _ _ ha, rel_term_beq_eq _ _ hb]
  · cases h

def sameHeaders : List HeaderInvariant → List HeaderInvariant → Bool
  | [], [] => true
  | .rel n r :: hs, .rel m s :: ks => n == m && sameRel r s && sameHeaders hs ks
  | _, _ => false

theorem sameHeaders_eq : ∀ {hs ks : List HeaderInvariant}, sameHeaders hs ks = true → hs = ks
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameHeaders] at h
  | .range _ :: _, _, h => by simp [sameHeaders] at h
  | .rel .. :: _, [], h => by simp [sameHeaders] at h
  | .rel .. :: _, .range _ :: _, h => by simp [sameHeaders] at h
  | .rel n r :: hs, .rel m s :: ks, h => by
    simp only [sameHeaders, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hr⟩, rest⟩ := h
    rw [sameRel_eq hr, sameHeaders_eq rest]

def sameLocal (i j : LocalInvariant) : Bool :=
  i.name == j.name && sameRel i.rel j.rel && i.certificate.isNone && j.certificate.isNone &&
    i.proofOffset == j.proofOffset

theorem sameLocal_eq {i j : LocalInvariant} (h : sameLocal i j = true) : i = j := by
  obtain ⟨n, r, c, p⟩ := i
  obtain ⟨m, s, d, q⟩ := j
  simp only [sameLocal, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨rfl, hr⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rw [sameRel_eq hr]

/-- The invariants the header of the loop `x` writes, none where one does not
read. -/
def writtenHeaders (x : SPos × Tree) : Option (List HeaderInvariant) :=
  (x.2.stmt.kids.filter (·.prod == "header_invariant")).mapM RelRead.headerInvariant

/-- `HeadersRead`, for headers whose invariants are comparisons. -/
def headersRead (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Bool :=
  src.fns.all fun f => (statementsOf f).all fun x =>
    match writtenHeaders x with
    | some hs => sameHeaders (sp.headerInvariants f x.1)
        (hs.map (HeaderInvariant.measures σ.toRelSetting (scopeNameTy src prm sp f (headerScope f x.1 x.2))))
    | none => false

theorem headersRead_sound {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (h : headersRead src prm sp = true) : HeadersRead src prm sp := by
  unfold HeadersRead
  intro f hf x hx
  have at_ := List.all_eq_true.mp (List.all_eq_true.mp h f hf) x hx
  split at at_
  · rename_i hs read
    exact ⟨hs, read, sameHeaders_eq at_⟩
  · cases at_

/-- `LocalsRead`, for invariant statements that are comparisons with no
certificate. -/
def localsRead (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Bool :=
  src.fns.all fun f => (statementsOf f).all fun x =>
    if x.2.stmt.prod = "invariant_stmt" then
      match RelRead.localInvariant x.2.stmt, sp.localInvariant f x.1 with
      | some i, some j => sameLocal j (i.measures σ.toRelSetting (scopeNameTy src prm sp f (scopeAt f x.1)))
      | _, _ => false
    else (sp.localInvariant f x.1).isNone

theorem localsRead_sound {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (h : localsRead src prm sp = true) : LocalsRead src prm sp := by
  unfold LocalsRead
  intro f hf x hx
  have at_ := List.all_eq_true.mp (List.all_eq_true.mp h f hf) x hx
  by_cases hp : x.2.stmt.prod = "invariant_stmt"
  · rw [ite_eq_left hp] at at_ ⊢
    split at at_
    · rename_i i j read given
      exact ⟨i, read, by rw [given, sameLocal_eq at_]⟩
    · cases at_
  · rw [ite_eq_right hp] at at_ ⊢
    exact Option.isNone_iff_eq_none.mp at_

end Decided

/-! ## What the conditions fix of a reading -/

section Sides

variable {σ : StateSetting}

/-- Whether a relation compares something with `t`. -/
def comparedWith (t : Term) : Rel → Bool
  | .cmp _ _ b => b.beq t
  | _ => false

def headerWith (t : Term) : HeaderInvariant → Bool
  | .rel _ r => comparedWith t r
  | _ => false

/-- Whether the header invariants given compare with `t` exactly where the
source's do at the program's types. -/
def headersAlike (src : Source) (prm : RowParams) (sp : SourceStateParams σ) (t : Term) : Bool :=
  src.fns.all fun f => (statementsOf f).all fun x =>
    match writtenHeaders x with
    | some hs => (sp.headerInvariants f x.1).map (headerWith t) ==
        (hs.map (HeaderInvariant.measures σ.toRelSetting (scopeNameTy src prm sp f (headerScope f x.1 x.2)))).map
          (headerWith t)
    | none => false

theorem HeadersRead.alike {src : Source} {prm : RowParams} {sp : SourceStateParams σ} (h : HeadersRead src prm sp)
    (t : Term) : headersAlike src prm sp t = true := by
  unfold headersAlike
  refine List.all_eq_true.mpr fun f hf => List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨hs, read, given⟩ := h f hf x hx
  have read : writtenHeaders x = some hs := read
  simp only [read, given, beq_self_eq_true]

/-- The same of the invariant statements. -/
def localsAlike (src : Source) (prm : RowParams) (sp : SourceStateParams σ) (t : Term) : Bool :=
  src.fns.all fun f => (statementsOf f).all fun x =>
    (sp.localInvariant f x.1).map (fun i => comparedWith t i.rel) ==
      (if x.2.stmt.prod = "invariant_stmt" then RelRead.localInvariant x.2.stmt else none).map fun i =>
        comparedWith t (i.measures σ.toRelSetting (scopeNameTy src prm sp f (scopeAt f x.1))).rel

theorem LocalsRead.alike {src : Source} {prm : RowParams} {sp : SourceStateParams σ} (h : LocalsRead src prm sp)
    (t : Term) : localsAlike src prm sp t = true := by
  unfold localsAlike
  refine List.all_eq_true.mpr fun f hf => List.all_eq_true.mpr fun x hx => ?_
  have at_ := h f hf x hx
  by_cases hp : x.2.stmt.prod = "invariant_stmt"
  · rw [ite_eq_left hp] at at_
    obtain ⟨i, read, given⟩ := at_
    rw [ite_eq_left hp, read, given]
    exact beq_self_eq_true _
  · rw [ite_eq_right hp] at at_
    rw [ite_eq_right hp, at_]
    rfl

end Sides

/-! ## A program with both kinds -/

/-- `bounded` reads an array through its parameter in a counted loop, whose
header names the binder and the array's length, and then states the length of
an array of its own. -/
def text : String := DeclaredPlaces.program
  ("fn bounded(values: &Array<u64, 4>) -> made: u64 reads(values) {\n" ++
    "  let kept = array_filled::<u64, 4>(value: 1_u64);\n  let total = 0_u64;\n" ++
    "  for (\n    i in 0_u64..4_u64,\n    invariant inside: i <= values^.len\n  ) {\n" ++
    "    set total = values^[i];\n  }\n  invariant whole: 4_u64 <= kept.len;\n  return total;\n}\n\n") []

/-- What the fixtures read of the program. -/
def reading (tree : Tree) : SourceStateParams sourceStateSetting :=
  let src := readSource tree
  sourceParams src (fnInfos tree src)

/-- The same with every invariant read at no type. -/
def atNoType {σ : StateSetting} (sp : SourceStateParams σ) : SourceStateParams σ :=
  { sp with
    headerInvariants := fun f q => ((stmtAt f.body q).bind fun s => writtenHeaders (q, s)).getD [] |>.map
      (HeaderInvariant.measures σ.toRelSetting fun _ => none)
    localInvariant := fun f q => (stmtAt f.body q).bind fun s =>
      if s.stmt.prod = "invariant_stmt" then
        (RelRead.localInvariant s.stmt).map (LocalInvariant.measures σ.toRelSetting fun _ => none)
      else none }

/-- What `check` says of a reading of the program, none where the text does
not read. -/
def judged (alter : SourceStateParams sourceStateSetting → SourceStateParams sourceStateSetting)
    (check : Source → RowParams → SourceStateParams sourceStateSetting → Bool) : Option Bool :=
  (DeclaredPlaces.treeOf text).map fun tree => check (readSource tree) DeclaredPlaces.params (alter (reading tree))

/-- The two lengths, each a measure. -/
def valuesLen : Term := .measure (.deref (.name "values")) "len"
def keptLen : Term := .measure (.name "kept") "len"

-- The reading at the program's types meets both (`headersRead_sound`,
-- `localsRead_sound`).
#guard judged id headersRead == some true
#guard judged id localsRead == some true
-- The reading at no type meets neither (`HeadersRead.alike`,
-- `LocalsRead.alike`), and it is one of the same invariants, each length a
-- field.
#guard judged atNoType (headersAlike · · · valuesLen) == some false
#guard judged atNoType (localsAlike · · · keptLen) == some false
#guard judged atNoType (fun src _ sp => src.fns.any fun f => (statementsOf f).any fun x =>
  (sp.headerInvariants f x.1).any (headerWith (.field (.deref (.name "values")) "len"))) == some true
#guard judged atNoType (fun src _ sp => src.fns.any fun f => (statementsOf f).any fun x =>
  (sp.localInvariant f x.1).any fun i => comparedWith (.field (.name "kept") "len") i.rel) == some true

/-- The type of `x` at the header of the program's loop, or before the loop. -/
def loopName (header : Bool) (x : String) : Option (Option Whitefoot.Ty) :=
  (DeclaredPlaces.treeOf text).bind fun tree =>
    let src := readSource tree
    src.fns.findSome? fun f => ((statementsOf f).find? (·.2.stmt.prod == "for_stmt")).map fun s =>
      scopeNameTy src DeclaredPlaces.params (reading tree) f
        (if header then headerScope f s.1 s.2 else scopeAt f s.1) x

-- The binder is in scope at the header and not at the loop's statement, and a
-- name nothing binds has no type.
#guard loopName true "i" == some (some (.int .u64)) && loopName false "i" == some none
#guard loopName true "kept" == some (some (.array .u64 4)) && loopName true "other" == some none

/-! ## An invariant the two maps read differently -/

/-- `i <= values^.len`, as its tokens read. -/
def bounded : HeaderInvariant := .rel "bounded" (.cmp .le (.name "i") (.field (.deref (.name "values")) "len"))

/-- What the program gives the two names: a reference to `Array<u64, 4>` and
the counter's `u64`. -/
def written (x : String) : Option MT :=
  if x == "values" then some (MT.ref (.one (.named (.prelude "Array") [.int 64 false] [.lit 4] [])))
  else if x == "i" then some (MT.owned (.int 64 false))
  else none

/-- Whether a header invariant is a comparison whose right side is a term. -/
def rightIs (t : Term) : HeaderInvariant → Bool
  | .rel _ (.cmp _ _ b) => b.beq t
  | _ => false

/-- At the program's types the right side is the array's measure; at no type
it stays a field. -/
theorem bounded_read :
    rightIs (.measure (.deref (.name "values")) "len") (bounded.measures secondCaseRelSetting written) = true ∧
      rightIs (.field (.deref (.name "values")) "len") (bounded.measures secondCaseRelSetting fun _ => none) = true ∧
      rightIs (.measure (.deref (.name "values")) "len") (bounded.measures secondCaseRelSetting fun _ => none) = false := by
  decide +kernel

/-- No type of the setting has a field, so the field the reading at no type
keeps has none, and the measure has one. -/
theorem sides_typed :
    (typeOf secondCaseRelSetting written (.field (.deref (.name "values")) "len")).isNone = true ∧
      (typeOf secondCaseRelSetting written (.measure (.deref (.name "values")) "len")).isSome = true := by
  decide +kernel

end Kernel.UntypedInvariantReadings
