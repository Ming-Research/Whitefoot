import Fixtures.UntypedInvariantReadings

/-!
# A separation certificate read at the program's types, and at none (#2109)

`SeparationsRead` says that a loop has the separation certificate it writes,
each measure its steps name read by the types the program gives the names in
scope there. The program below has a certificate that names two lengths, one
through a reference. The fixtures' own reading of it, which finds the types in
its own way, meets the condition; the same certificate read at no type takes
each length as a field and does not.
-/

namespace CertificateTypesTesting

open Kernel Fixture UntypedInvariantReadings

/-! ## The condition, decided for comparisons -/

section Decided

variable {σ : StateSetting}

def sameStep : ProofUse → ProofUse → Bool
  | .cmp o a b, .cmp p c d => o == p && a.beq c && b.beq d
  | _, _ => false

theorem sameStep_eq {r s : ProofUse} (h : sameStep r s = true) : r = s := by
  unfold sameStep at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, ha⟩, hb⟩ := h
    rw [rel_term_beq_eq _ _ ha, rel_term_beq_eq _ _ hb]
  · cases h

def sameSteps : List ProofUse → List ProofUse → Bool
  | [], [] => true
  | s :: ss, t :: ts => sameStep s t && sameSteps ss ts
  | _, _ => false

theorem sameSteps_eq : ∀ {ss ts : List ProofUse}, sameSteps ss ts = true → ss = ts
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameSteps] at h
  | _ :: _, [], h => by simp [sameSteps] at h
  | s :: ss, t :: ts, h => by
    simp only [sameSteps, Bool.and_eq_true] at h
    rw [sameStep_eq h.1, sameSteps_eq h.2]

def sameSeparation (c e : SeparationCertificate) : Bool :=
  c.lower == e.lower && c.higher == e.higher && sameSteps c.steps e.steps

theorem sameSeparation_eq {c e : SeparationCertificate} (h : sameSeparation c e = true) : c = e := by
  obtain ⟨a, b, ss⟩ := c
  obtain ⟨a', b', ts⟩ := e
  simp only [sameSeparation, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, rfl⟩, hs⟩ := h
  rw [sameSteps_eq hs]

/-- `SeparationsRead`, for certificates whose steps are comparisons. -/
def separationsRead (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Bool :=
  src.fns.all fun f => (statementsOf f).all fun x =>
    match x.2.stmt.kids.find? (·.prod == "apart_clause") with
    | some n =>
      match RelRead.apartClause n, sp.separation f x.1 with
      | some c, some e =>
        sameSeparation e (c.measures σ.toRelSetting (separationNameTy src prm sp f x.1 x.2 c))
      | _, _ => false
    | none => (sp.separation f x.1).isNone

theorem separationsRead_sound {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (h : separationsRead src prm sp = true) : SeparationsRead src prm sp := by
  unfold SeparationsRead
  intro f hf x hx
  have at_ := List.all_eq_true.mp (List.all_eq_true.mp h f hf) x hx
  cases found : x.2.stmt.kids.find? (·.prod == "apart_clause") with
  | none =>
    rw [found] at at_
    exact Option.isNone_iff_eq_none.mp at_
  | some n =>
    rw [found] at at_
    dsimp only at at_ ⊢
    split at at_
    · rename_i c e read given
      exact ⟨c, read, by rw [given, sameSeparation_eq at_]⟩
    · cases at_

/-- Whether a step compares something with `t`. -/
def stepWith (t : Term) : ProofUse → Bool
  | .cmp _ _ b => b.beq t
  | _ => false

/-- Whether the certificates given have a comparison with `t` exactly where
the source's do at the program's types. -/
def separationsAlike (src : Source) (prm : RowParams) (sp : SourceStateParams σ) (t : Term) : Bool :=
  src.fns.all fun f => (statementsOf f).all fun x =>
    (sp.separation f x.1).map (fun c => c.steps.map (stepWith t)) ==
      ((x.2.stmt.kids.find? (·.prod == "apart_clause")).bind RelRead.apartClause).map fun c =>
        (c.measures σ.toRelSetting (separationNameTy src prm sp f x.1 x.2 c)).steps.map (stepWith t)

theorem separationsRead_alike {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (h : SeparationsRead src prm sp) (t : Term) : separationsAlike src prm sp t = true := by
  unfold separationsAlike
  refine List.all_eq_true.mpr fun f hf => List.all_eq_true.mpr fun x hx => ?_
  have at_ := h f hf x hx
  cases found : x.2.stmt.kids.find? (·.prod == "apart_clause") with
  | none =>
    rw [found] at at_
    dsimp only at at_
    rw [at_]
    rfl
  | some n =>
    rw [found] at at_
    obtain ⟨c, read, given⟩ := at_
    rw [given, Option.bind_some, read]
    exact beq_self_eq_true _

end Decided

/-! ## A certificate that names two lengths -/

def text : String := DeclaredPlaces.program
  ("fn bounded(values: &Array<u64, 4>) -> made: u64 reads(values) {\n" ++
    "  let kept = array_filled::<u64, 4>(value: 1_u64);\n" ++
    "  for (\n    i in 0_u64..4_u64,\n    apart(a, b) {\n" ++
    "      use (a <= values^.len);\n      use (b <= kept.len);\n    }\n  ) {\n" ++
    "    let m = 0_u64;\n  }\n  return 0_u64;\n}\n\n") []

/-- The certificate as it is written, no name's type known. -/
def untyped {σ : StateSetting} (sp : SourceStateParams σ) : SourceStateParams σ :=
  { sp with separation := fun f q => (stmtAt f.body q).bind fun s => RelRead.separation s.stmt }

/-- What `check` says of a reading of the program, none where the text does
not read. -/
def judged (alter : SourceStateParams sourceStateSetting → SourceStateParams sourceStateSetting)
    (check : Source → RowParams → SourceStateParams sourceStateSetting → Bool) : Option Bool :=
  (DeclaredPlaces.treeOf text).map fun tree => check (readSource tree) DeclaredPlaces.params (alter (reading tree))

/-- Whether some loop's certificate has a step that compares with `t`. -/
def steps (t : Term) (src : Source) (_ : RowParams) (sp : SourceStateParams sourceStateSetting) : Bool :=
  src.fns.any fun f => (statementsOf f).any fun x => (sp.separation f x.1).any fun c => c.steps.any (stepWith t)

-- The reading at the program's types meets the condition
-- (`separationsRead_sound`), each length a measure.
#guard judged id separationsRead == some true
#guard judged id (steps valuesLen) == some true
#guard judged id (steps keptLen) == some true
-- The reading at no type does not (`separationsRead_alike`), and it has the
-- same steps, each length a field.
#guard judged untyped (separationsAlike · · · valuesLen) == some false
#guard judged untyped (separationsAlike · · · keptLen) == some false
#guard judged untyped (steps (.field (.deref (.name "values")) "len")) == some true
#guard judged untyped (steps (.field (.name "kept") "len")) == some true
-- Nor does one that gives the loop no certificate.
#guard judged (fun sp => { sp with separation := fun _ _ => none }) (separationsAlike · · · valuesLen) == some false

/-- The type a name has in the certificate of the program's loop. -/
def nameTy (x : String) : Option (Option Whitefoot.Ty) :=
  (DeclaredPlaces.treeOf text).bind fun tree =>
    let src := readSource tree
    src.fns.findSome? fun f => (statementsOf f).findSome? fun s => (RelRead.separation s.2.stmt).map fun c =>
      separationNameTy src DeclaredPlaces.params (reading tree) f s.1 s.2 c x

-- The two iterations' names have the binder's type, and a name of the body or
-- one nothing binds has none.
#guard ["a", "b", "i"].all fun x => nameTy x == some (some (.int .u64))
#guard nameTy "kept" == some (some (.array .u64 4))
#guard nameTy "m" == some none && nameTy "other" == some none

end CertificateTypesTesting
