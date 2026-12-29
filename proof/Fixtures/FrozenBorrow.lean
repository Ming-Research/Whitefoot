import Fixtures.RowPlaces
import Whitefoot.FrozenBorrow
import Whitefoot.PremiseFormsProof

/-! # Frozen operand and retention contrasts (#2287) -/

namespace RowPlaces.Frozen

open Kernel Kernel.FrozenBorrow OwnFixture.EntryStartTesting

def zero : ObjId := ([], 0)
def callerLink (name : String) : Link := ⟨.binding ([], 0) name, zero⟩
def lent : Loan := ⟨[callerLink "k"], frozenValue, .ref frozenValue, initial.store, 0⟩

theorem entryLoan : Entry body loan "r" lent zero := by
  refine ⟨⟨"u64", List.mem_cons_self⟩, List.mem_cons_self, by decide +kernel, rfl, rfl, rfl,
    .caller (v := .handle zero) List.mem_cons_self rfl ?_, ?_, .inl List.mem_cons_self, rfl⟩
  · intro w hw
    cases hw
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rfl

def context : Context SourcePt :=
  ⟨initial, strand, frame, Code.rowAt program frame.point frame.act⟩

def reference : Read := ⟨[], initial.store, param.place, param, lent.value⟩
def useValue : Read := ⟨[.access param none], initial.store, frozenValue, value, .owned (OwnFixture.u 5)⟩

theorem entryChecked : Checked context ⟨useValue, .borrowed reference lent 1⟩ zero := by
  have first : Occurs context reference := ⟨⟨_, .entry⟩, rfl, by decide +kernel, rfl⟩
  refine ⟨⟨⟨_, .step .entry (.read (a := param) (v := lent.value) rfl first.defined first.returns)⟩,
    rfl, by decide +kernel, rfl⟩,
    .borrowed first ⟨[], rfl⟩ entryLoan.formation ?_ entryLoan.lookup ?_ ?_ rfl⟩
  · exact ⟨⟨"r", rfl⟩, rfl, ⟨[frozenValue], rfl, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · refine ⟨Nat.zero_le _, ?_, entryLoan.lookup⟩
    intro l hl e he
    obtain rfl := List.mem_singleton.mp hl
    change e ∈ [⟨[], .create zero, [], false⟩, ⟨[], .refBind param.place.root [frozenValue] lent.value.support, [], false⟩,
      ⟨[], .refBind (.binding loan.act (entryName "r")) [frozenValue] lent.value.support, [], false⟩,
      ⟨[], .access param, [], false⟩] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl
  · intro l hl ob get
    obtain rfl := List.mem_singleton.mp hl
    change some ({ kind := .frozen, handles := 1 } : Obj) = some ob at get
    cases get
    rfl

theorem entryLive : Kernel.RowPlaces.Live initial [param] frozenValue :=
  entryChecked.live ⟨storedHandlesLive_of_storedHandlesLiveB (by decide +kernel),
    handlesCounted_of_handlesCountedAt (by decide +kernel)⟩

end RowPlaces.Frozen
