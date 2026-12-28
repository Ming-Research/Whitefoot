import Whitefoot.DescribeProof.Expressions.Taken

/-!
# The two saved values of an exchange [OP-11]

After resolving the operands the only possible stops are ownership stops.
The first store update supplies the store of the second, but neither value
comes from that intermediate store.
-/

namespace Kernel.DescribeProof

variable {σ : StateSetting} {Q : Type}

/-- The names of the values read are used in reverse order by the writes. -/
theorem exchange_acts {rd : ActReads σ} {fuel : Nat} {name x : String} {first second : Tree}
    {acts : List (Act σ)} (made : exchangeActs rd fuel name first second = some (acts, x)) :
    ∃ as bs (p q : PlaceAt) r₁ r₂ w₁ w₂ ty,
      placeActs rd (name ++ " operand 0") fuel first = some (as, p) ∧
      placeActs rd (name ++ " operand 1") fuel second = some (bs, q) ∧
      rd.litTy .unit = some ty ∧
      p.reading (σ := σ) (name ++ " operand 0") = some r₁ ∧
      q.reading (σ := σ) (name ++ " operand 1") = some r₂ ∧
      p.writing (σ := σ) (name ++ " operand 1") (name ++ " first written") = some w₁ ∧
      q.writing (σ := σ) (name ++ " operand 0") (name ++ " second written") = some w₂ ∧
      acts = as ++ bs ++ [r₁, r₂, w₁, w₂, .lit name .unit ty] ∧ x = name := by
  unfold exchangeActs at made
  obtain ⟨⟨as, p⟩, ha, h⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨⟨bs, q⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ty, unit, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r₁, rp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r₂, rq, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w₁, wp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w₂, wq, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  exact ⟨as, bs, p, q, r₁, r₂, w₁, w₂, ty, ha, hb, unit, rp, rq, wp, wq, rfl, rfl⟩

private theorem walk_write (r : StrandReach) (plain : r.redirect = []) (s : Store) (p : Place) (v : Held) :
    (∃ t, s.put p (some v) = some t ∧
      Walks (Q := Q) r s (fun k : Unit → Row Q => .write p v (k ()))
        (.gives t (changeRecords p (some v)) ())) ∨
    Walks (Q := Q) r s (fun k : Unit → Row Q => .write p v (k ())) (.stops whyWriteUndefined) := by
  have same : p.redirectBy r.redirect = p := by rw [plain]; rfl
  cases defn : ({ kind := .write, place := p } : Access).defined s r.writeHolding with
  | false => exact .inr fun k acc => by simp [execRow, same, defn]
  | true =>
    cases put : s.put p (some v) with
    | none => exact .inr fun k acc => by simp [execRow, same, defn, put]
    | some t => exact .inl ⟨t, rfl, fun k acc => by simp [execRow, same, defn, put, changeRecords]⟩

/-- The actual walk, including the case where the two selected places coincide. -/
theorem exchange_walk (r : StrandReach) (plain : r.redirect = []) (s : Store) (p q : Place) :
    let W := fun k : Held → Row Q => Row.exchange p q (k (.owned .unit))
    (∃ x y mid last, s.get? p = some x ∧ s.get? q = some y ∧
      s.put p (some y) = some mid ∧ mid.put q (some x) = some last ∧
      Walks r s W (.gives last
        ([.access { kind := .read, place := p } none, .access { kind := .read, place := q } none] ++
          changeRecords p (some y) ++ changeRecords q (some x)) (.owned .unit))) ∨
    ∃ why, stuckOwner why = some .ownership ∧ Walks r s W (.stops why) := by
  dsimp only
  have same : ∀ a : Place, a.redirectBy r.redirect = a := fun a => by rw [plain]; rfl
  have left := walks_read (P := Q) r s p
  have right := walks_read (P := Q) r s q
  rw [same] at left right
  rcases left with ⟨x, px, readP⟩ | ⟨why, owner, stop⟩
  · rcases right with ⟨y, qy, readQ⟩ | ⟨why, owner, stop⟩
    · rcases walk_write (Q := Q) r plain s p y with ⟨mid, first, writeP⟩ | stop
      · rcases walk_write (Q := Q) r plain mid q x with ⟨last, second, writeQ⟩ | stop
        · refine .inl ⟨x, y, mid, last, px, qy, first, second, fun k acc => ?_⟩
          unfold Row.exchange
          rw [readP, readQ, writeP (fun _ => .write q x (k (.owned .unit))), writeQ (fun _ => k (.owned .unit))]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        · refine .inr ⟨whyWriteUndefined, by decide +kernel, fun k acc => ?_⟩
          unfold Row.exchange
          rw [readP, readQ, writeP (fun _ => .write q x (k (.owned .unit)))]
          exact stop (fun _ => k (.owned .unit)) _
      · refine .inr ⟨whyWriteUndefined, by decide +kernel, fun k acc => ?_⟩
        unfold Row.exchange
        rw [readP, readQ]
        exact stop (fun _ => .write q x (k (.owned .unit))) _
    · refine .inr ⟨why, owner, fun k acc => ?_⟩
      unfold Row.exchange
      rw [readP]
      exact stop (fun y => .write p y (.write q x (k (.owned .unit)))) _
  · exact .inr ⟨why, owner, fun k acc =>
      stop (fun x => .read q fun y => .write p y (.write q x (k (.owned .unit)))) acc⟩

end Kernel.DescribeProof
