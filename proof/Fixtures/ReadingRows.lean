import Fixtures.ReadingProbe
import Whitefoot.ReadProgram.RowReading

namespace Kernel.ReadProgram.Probes
open Fixtures Laws
local instance : DecidableEq Ty := Ty.decEq

-- Use the operation table on the only signature the loop needs.
def products (I : ChapterInput) : Laws.Lookup := fun name args ts =>
  if name = "*" ∧ args = [] ∧ ts = [Ty.u64,Ty.u64] then
    opRowType I.inv [] name [] ts
  else none

theorem productsFit (I : ChapterInput) : ResultsFit (products I) I := by
  intro name args ts t ws w lookup fit applied
  unfold products at lookup
  split at lookup
  · rename_i h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have same : some Ty.u64 = some t := lookup
    cases same
    rcases ws with _ | ⟨a, _ | ⟨b,_ | ⟨_,_⟩⟩⟩
    · cases fit
    · simp [allFit] at fit
    · simp only [allFit, Bool.and_true, Bool.and_eq_true] at fit
      have ha : I.typed a wordMT = true := fit.1
      have hb : I.typed b wordMT = true := fit.2
      obtain ⟨x, rfl⟩ := ChapterInput.typed_integer (I := I) (b := 64) (s := false) ha
      obtain ⟨y, rfl⟩ := ChapterInput.typed_integer (I := I) (b := 64) (s := false) hb
      have answer : (tableOperation "*" [] [.int 64 false x,.int 64 false y]).toOption = some w := by
        rw [applied]; rfl
      have result := wordRow_typed rows_mul Values.exact2_typed.2.2.1 rfl
        (mtTyped_u64 (z := x) ha) (mtTyped_u64 (z := y) hb)
        (table_applies (by decide +kernel) answer)
      obtain ⟨z, rfl⟩ := mtTyped_int result
      exact mtTyped_inRange result
    · simp [allFit] at fit
  · cases lookup

def loopAnswers : Bool := Id.run do
  let .ok r := readParallel given ReadingExample.times | return false
  let p := r.code.base.params
  let src := r.built.source
  let check := Laws.agrees r.built r.outer p r.input
  return r.unread.isEmpty && (src.fns.all fun f => (typedExprs f).all (check (products r.input) f)) &&
    !(src.fns.all fun f => (typedExprs f).all (check (fun _ _ _ => none) f))
#guard loopAnswers

end Kernel.ReadProgram.Probes
