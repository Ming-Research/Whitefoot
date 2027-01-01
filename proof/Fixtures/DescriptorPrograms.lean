import Fixtures.DescriptorPrograms.Programs
import Whitefoot.DescribeProof.Expressions.PlaceViews

namespace Kernel.DescriptorPrograms

open DescriptorTests (store binding segs sub)
open ChapterSettingCases (input σ)
open DescribeProof

-- A reference with no declared reads can supply a type-fixed length.
-- The same capacity on a window says nothing about its current length.
private def unreadLength (base : Ty) (expected : Option Term) : Bool :=
  let st := stateAtEntry σ
    { fn := "probe", params := [("a", .ref (.one base), true)], ctx := {},
      contract := { params := ["a"], result := "result", requires := [], ensures := [] } }
  let p : ActPath := ⟨.through "&a", []⟩
  (st.bindMeasured p "len").isNone && (st.lengthAt p).map Prod.snd == expected

#guard unreadLength (Ty.prelude "Array" [Ty.u64] [.lit 2]) (some (.lit 64 false 2))
#guard unreadLength (Ty.prelude "Slots" [Ty.u64] [.lit 2]) none

def pastState (base : Ty) (idx : Nat) : State σ :=
  { roots := [("owner","v")]
    nodes := [⟨"v",.ver .base,.owned base⟩,⟨"i",.val (.lit (u64V idx)),.owned Ty.u64⟩] }

def pastArrival (w : Owned) (idx : Nat) : ArrivalAt σ :=
  { store := store w idx, entry := store w idx,
    place := fun x => if x == "owner" then some (binding "owner") else none
    took := fun _ => none, history := ([] : ValidityDigest) }

theorem past_covered {w : Owned} {base : Ty} (idx : Nat)
    (ok : typedHeld σ (.owned w) (.owned base) = true) :
    Covers σ (pastState base idx) (pastArrival w idx) := by
  let a := pastArrival w idx
  refine ⟨{base := fun _ => some w, own := fun _ => none, place := a.place, took := a.took},
    rfl, rfl, (fun _ h => by cases h), ?_, (fun _ h => by cases h)⟩
  intro r mem
  cases List.mem_singleton.mp mem
  refine ⟨binding "owner", rfl, rfl, ?_, ?_⟩
  · intro h ty stored type
    have stored : some (Held.owned w) = some h := stored
    have type : some (MT.owned base) = some ty := type
    cases stored; cases type; exact ok
  · intro absent
    cases absent

private theorem length_view {ρ : StateSetting} {st view : State ρ} {ty : ρ.Ty} {t : Term}
    (whole : st.projectionOf "owner" = none)
    (measured : st.bindMeasured ⟨.root "owner",[]⟩ "len" = some (view,t,ty))
    (has : ρ.hasMeasure ty "len" = true) :
    ∃ len, st.lengthAt ⟨.root "owner",[]⟩ = some (view,len) ∧
      (fixedLen ρ ty t = some len ∨ len = .measure t "len") := by
  cases e : fixedLen ρ ty t with
  | some n => exact ⟨n, by simp [State.lengthAt,State.lengthBase,whole,measured,e], .inl rfl⟩
  | none => exact ⟨_, by simp [State.lengthAt,State.lengthBase,whole,measured,e,has], .inr rfl⟩

-- The first missing selector now has evidence even at a covered input.
set_option maxHeartbeats 1200000 in
theorem past_named (laws : StateLaws σ) {base : Ty} {w : Owned} {idx n : Nat} {d : DescriptorBorrow}
    (well : (pastState base idx).WellFormed = true)
    (first : (Act.own "r extent" (σ.int 64 false)).formedIn (pastState base idx) = true)
    (typed : σ.typed w (.owned base) = true) (agg : ∀ b s j, w ≠ .int b s j)
    (len : w.at? [Layout.len] = some (.int 64 false n))
    (offset : typedHeld σ (.owned (u64V idx)) (.owned Ty.u64) = true)
    (past : (d.selector = .segment ∧ input.cells.segmented base = true ∧ n ≤ idx ∧
      σ.measure (.owned base) "len" w = some n ∧ σ.hasMeasure (.owned base) "len" = true) ∨
      (d.selector = .page 512 ∧ 0 < input.cells.pageSize base ∧ n ≤ idx * input.cells.pageSize base ∧
      σ.measure (.owned base) MeasureCell.pageCount.name w = some idx)) :
    DescriptorNamed d (⟨binding "owner",[]⟩, none)
      (descriptorActs "r" "owner" [] (MT.ref (.run false Ty.u64)) d.selector "i")
      "r" (pastState base idx) (pastArrival w idx) (fun _ => True) := by
  let st := (pastState base idx).perform (.own "r extent" (σ.int 64 false))
  have wf : st.WellFormed = true := (StateProof.ValueActs.perform_wf transfersExtend laws well first).2
  refine descriptor_stops (FormsProof.taken_own first (h := .owned (u64V 0)) (by rfl) _ _) ?_
  intro v _ cov
  obtain ⟨p, place, agree⟩ := cov.2.2.2.1 ("owner","v") List.mem_cons_self
  have place : some (binding "owner") = some p := place
  cases place
  have off : OperandHolds σ st v "i" (.owned (u64V idx)) := by
    refine ⟨?_,.owned Ty.u64,rfl,offset⟩
    have inRange := (Bool.and_eq_true_iff.mp offset).1
    change Option.filter (fun h => inTypeRange σ h (.owned Ty.u64)) (some (.owned (u64V idx))) = _
    simp [inRange]
  refine ⟨input.cells.overModes, "v", MT.owned base, w, n, "i", idx, rfl, rfl, rfl, ?_, len, off, ?_, ?_⟩
  · exact agree.1.symm
  · intro a covered
    have here : v.place "owner" = some (binding "owner") := by rw [cov.2.1]; rfl
    obtain ⟨p',at_,ag⟩ := covered.2.2.2.1 ("owner","v") List.mem_cons_self
    have same : some (binding "owner") = some p' := here.symm.trans (covered.2.1 ▸ at_)
    cases same
    have got : a.store.get? (binding "owner") = some (.owned w) := ag.1.trans agree.1.symm
    let q : PlaceAt := {root := some "owner", path := []}
    have based := FormsProof.based_root laws wf (fun _ _ _ _ h => by cases h) covered
      (q := q) (root := "owner") rfl (fun x fresh => by
        simp only [Act.formedIn, fresh]
        rfl) got
      ⟨(fun r eq => by cases eq; unfold placeUnder placeAtPath; rw [here]; rfl), fun h => by cases h⟩
      ⟨(fun r eq => by cases eq; intro _ h; cases h), fun h => by cases h⟩ (ty := .owned base) rfl
    obtain ⟨S,z,y,well',cov',content,type,keep,read⟩ := based
    have measured : ∀ m, st.bindMeasured ⟨.root "owner",[]⟩ m =
        some ((S.bindOperand "the base" "the base's version" y).1,
          (S.bindOperand "the base" "the base's version" y).2, .owned base) := fun _ => read
    rcases past with ⟨sel,_,le,measure,has⟩ | ⟨sel,_,_,measure⟩
    · refine ⟨S,z,y,w,.owned base,n,well',cov',content,type,typed,agg,keep _ _ off,by omega,?_⟩
      rw [sel]
      refine ⟨measure,?_⟩
      have whole : st.projectionOf "owner" = none := by rfl
      exact length_view whole (measured _) has
    · refine ⟨S,z,y,w,.owned base,idx,well',cov',content,type,typed,agg,keep _ _ off,Int.le_refl _,?_⟩
      rw [sel]
      exact ⟨measure,measured _⟩
  · rcases past with ⟨sel,seg,le,_⟩ | ⟨sel,page,le,_⟩
    · exact .inl ⟨by rw [sel]; rfl,seg,le⟩
    · exact .inr ⟨by rw [sel]; rfl,page,le⟩

example : Covers σ (pastState seg 3) (pastArrival segs 3) := past_covered _ (by rfl)
example : Covers σ (pastState pg 1) (pastArrival pageValue 1) := past_covered _ (by rfl)

example (laws : StateLaws σ) (d : DescriptorBorrow) (sel : d.selector = .segment) :
    DescriptorNamed d (⟨binding "owner",[]⟩, none)
      (descriptorActs "r" "owner" [] (MT.ref (.run false Ty.u64)) d.selector "i")
      "r" (pastState seg 3) (pastArrival segs 3) (fun _ => True) :=
  past_named laws (base := seg) (idx := 3) (w := segs) (n := 3) rfl (by decide +kernel) rfl (fun _ _ _ e => by cases e) rfl rfl (.inl ⟨sel,rfl,by decide,rfl,rfl⟩)

example (laws : StateLaws σ) (d : DescriptorBorrow) (sel : d.selector = .page 512) :
    DescriptorNamed d (⟨binding "owner",[]⟩, none)
      (descriptorActs "r" "owner" [] (MT.ref (.run false Ty.u64)) d.selector "i")
      "r" (pastState pg 1) (pastArrival pageValue 1) (fun _ => True) :=
  past_named laws (base := pg) (idx := 1) (w := pageValue) (n := 2) rfl (by decide +kernel) rfl (fun _ _ _ e => by cases e) rfl rfl (.inr ⟨sel,by decide,by decide,rfl⟩)

end Kernel.DescriptorPrograms
