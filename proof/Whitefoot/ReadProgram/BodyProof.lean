module

public import Whitefoot.ReadProgram.NamesAgree
public import Whitefoot.ReadProgram.BoundaryProof

@[expose] public section


namespace Kernel.ReadProgram

theorem success {E A B : Type} {x : Except E A} {k : A → Except E B} {b : B}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a,rfl,h⟩

theorem mapped_ok {E F A : Type} {x : Except E A} {k : E → F} {a : A}
    (h : x.mapError k = .ok a) : x = .ok a := by
  cases x <;> cases h
  rfl

section
open ReadBodies
variable {T : Type} [DecidableEq T]

def header (b : Body T) := (b.params,b.results,b.row,b.host)

theorem numbered_header {applies : Ev T → Bool} {f : SourceFn} {sig : Body T} {pts : Drafts T} {m : Made T}
    {part : ReadBody T} (read : number applies f sig pts m = .ok part) :
    header part.body = header sig := by
  unfold number at read
  obtain ⟨_,_,read⟩ := success read
  obtain ⟨_,_,read⟩ := success read
  cases read
  rfl

theorem drafts_signature {inp : ReadBodies.Inputs T} {f : SourceFn} {place : Placing T}
    {x : Body T × Drafts T × Made T} (read : readDrafts inp f place = .ok x) :
    inp.sigs.find? (·.1 == f.name) = some (f.name,x.1) := by
  unfold readDrafts at read
  dsimp only at read
  split at read
  · split at read
    · rename_i name sig found
      have same : name = f.name := by simpa using List.find?_some found
      subst name
      split at read
      · cases read
      split at read
      · cases read
      repeat obtain ⟨_,_,read⟩ := success read
      cases read
      exact found
    · cases read
  · cases read

theorem body_header {inp : ReadBodies.Inputs T} {f : SourceFn} {place : Placing T}
    {part : ReadBody T} (read : readBody inp f place = .ok part) :
    ∃ sig, inp.sigs.find? (·.1 == f.name) = some (f.name,sig) ∧ header part.body = header sig := by
  unfold readBody at read
  obtain ⟨⟨sig,_,_⟩,drafts,read⟩ := success read
  obtain ⟨_,_,read⟩ := success read
  exact ⟨sig,drafts_signature drafts,numbered_header (mapped_ok read)⟩
end
end Kernel.ReadProgram
