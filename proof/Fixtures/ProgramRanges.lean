import Fixtures.ProgramBodiesDefs
import Fixtures.ProgramFilesDefs
import Whitefoot.ReadProgram.Agreement

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def rangesMatch (p : SourceProgram) : Bool :=
  let cs := (project (inputs p none 64) p).outer.calls
  !cs.isEmpty && cs.all fun c =>
    ((R p).params p |>.target c.caller c.offset).any fun t =>
      ((R p).declaration p t.name).any fun (s,_,_) =>
        t.params.all fun q => (s.ranges.lookup q.1).isSome == (q.2 == .rangeRef)

#guard [readBytes,closeFile,libraryOnly].all rangesMatch

/-- The parts of each declaration a call finds, as `declarationFit` asks them:
formation, the kinds of the references, the state of a close and the writes of
a host. -/
def declarationParts (p : SourceProgram) : List (String × List Bool) :=
  let r := project (inputs p none 64) p
  let σ := r.input.chapterSetting
  r.outer.calls.filterMap fun c => do
    let t ← (R p).params p |>.target c.caller c.offset
    let (s, ty, _) ← declarationOf? r.built r.outer σ some t.name
    return (t.name, [s.formed, t.params.all fun q => (s.ranges.lookup q.1).isSome == (q.2 == .rangeRef),
      !t.closes || closeFit σ s ty, !(t.kind matches .host ..) || hostFit σ s t.name])

/-- A close of a state whose type carries an invariant. -/
def closeCounter := bundle "struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

fn main(cell: Shared<Index>) -> result: u64 pure waits {
  match shared_close::<Index>(shared: move cell) {
    Some(value: index) => {
      return index.value;
    }
    None() => {
      return 0_u64;
    }
  }
}
"

#guard ((project (inputs closeCounter none 64) closeCounter).outer.calls.length == 1)
#guard [readBytes,closeFile,libraryOnly,closeCounter].all fun p =>
  (project (inputs p none 64) p).declarationsFit && (declarationParts p).all (·.2.all id)

/-! Wrong declarations beside the one of `read_at`, which writes its two
references whole and then its run. -/

def readAtFit (change : ∀ {σ : StateSetting}, EntrySig σ → EntrySig σ) : Option Bool :=
  let r := project (inputs readBytes none 64) readBytes
  let σ := r.input.chapterSetting
  r.outer.calls.head?.bind fun c => do
    let t ← (R readBytes).params readBytes |>.target c.caller c.offset
    let (s, ty, _) ← declarationOf? r.built r.outer σ some t.name
    return declarationFit { t with params := t.params.map fun q =>
      (q.1, if ((change s).ranges.lookup q.1).isSome then .rangeRef else q.2) } (change s) ty

#guard readAtFit id == some true
-- Two adjacent runs among the writes, with the target's modes changed alike.
#guard readAtFit (fun s => { s with ranges := ("file",.contiguous) :: s.ranges }) == some false
-- A parameter the contract does not list.
#guard readAtFit (fun s => { s with params := s.params.drop 1 }) == some false

/-- A postcondition that reads through a reference held in a field. It selects
no parameter's reference, so only its missing stability refuses it. -/
def throughField : Ensures := ⟨none,.rel (.bare (.deref (.field (.name "file") "ref")))⟩

#guard (throughField.atResult "result").1.readUses.all (·.selection.isNone)
#guard readAtFit (fun s => { s with contract := { s.contract with ensures := throughField :: s.contract.ensures } }) ==
  some false
end ProgramReader

#print axioms Kernel.ReadProgram.declarations_agree
