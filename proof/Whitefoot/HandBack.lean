module

public import Whitefoot.Concurrency

/-! The last row of a member [REF-2]. The caller supplies the names and
their owners independently of the row and of the values read. -/

@[expose] public section


namespace Kernel

/-- Whether a returning member leaves its receiver's binding as it is. The
value it holds under the name is no reference, or names a place of the
member's own activation, which ends here with the place. -/
def HandBack.departing (own : ActId) (v : Held) : Bool :=
  v.targets.isNone || v.places.any fun p => match p.root with
    | .binding a _ => a == own
    | _ => false

def Row.handBackEach {P : Type} (own : ActId) (owner : String → ActId) : List String → Row P
  | [] => .finish (.ret [])
  | n :: ns =>
    .read (Place.binding own n) fun h =>
      if HandBack.departing own h then handBackEach own owner ns
      else .write (Place.binding (owner n) n) h (handBackEach own owner ns)

namespace HandBack

def read (own : ActId) (n : String) : Access := { kind := .read, place := Place.binding own n }

def write (dest : ActId) (n : String) : Access := { kind := .write, place := Place.binding dest n }

/-- The whole event list, including the records before this row. Each
successive read uses the store left by the preceding binding. -/
inductive Steps (own : ActId) (owner : String → ActId) (r : StrandReach) :
    List String → Store → List RowEvent → Store → List RowEvent → Prop
  | done (t acc) : Steps own owner r [] t acc t acc
  | skip {n ns t acc u es v} :
      (read own n).defined t r.holding = true →
      t.get? (Place.binding own n) = some v → departing own v = true →
      Steps own owner r ns t (acc ++ [.access (read own n) none]) u es →
      Steps own owner r (n :: ns) t acc u es
  | put {n ns t acc u es v} :
      (read own n).defined t r.holding = true →
      t.get? (Place.binding own n) = some v → departing own v = false →
      (write (owner n) n).defined t r.writeHolding = true →
      Steps own owner r ns (t.setRoot (.binding (owner n) n) (some v))
        (acc ++ [.access (read own n) none] ++
          RowEvent.ofWrite (write (owner n) n) (Place.binding (owner n) n) v) u es →
      Steps own owner r (n :: ns) t acc u es

variable {P : Type} {own : ActId} {owner : String → ActId} {r : StrandReach}
  {ns : List String} {t u : Store} {acc es : List RowEvent} {ctl : Control P}

private theorem plainPlace (p : Place) : p.redirectBy [] = p := rfl

theorem Steps.run (plain : r.redirect = []) (steps : Steps own owner r ns t acc u es) :
    execRow r (Row.handBackEach (P := P) own owner ns) t acc = .ok u es (.ret []) := by
  induction steps with
  | done => rfl
  | skip d get skip _ ih =>
    unfold read at d
    simp only [Row.handBackEach, execRow, plain, plainPlace, d, get, skip, ite_true]
    exact ih
  | put d get keep valid _ ih =>
    unfold read at d
    unfold write at valid
    simp only [Row.handBackEach, execRow, plain, plainPlace, d, get, keep, Bool.false_eq_true, ite_false, valid]
    exact ih

theorem stepsOfRun (plain : r.redirect = [])
    (run : execRow r (Row.handBackEach own owner ns) t acc = .ok u es ctl) :
    ctl = .ret [] ∧ Steps own owner r ns t acc u es := by
  induction ns generalizing t acc with
  | nil =>
    simp only [Row.handBackEach, execRow] at run
    cases run
    exact ⟨rfl, .done _ _⟩
  | cons n ns ih =>
    rw [Row.handBackEach, execRow, plain, plainPlace] at run
    split at run
    · rename_i v d get
      split at run
      · rename_i skip
        obtain ⟨ret, steps⟩ := ih run
        exact ⟨ret, .skip d get skip steps⟩
      · rename_i keep
        rw [execRow, plain, plainPlace] at run
        split at run
        · rename_i store valid put
          change some (t.setRoot (.binding (owner n) n) (some v)) = some store at put
          cases put
          obtain ⟨ret, steps⟩ := ih run
          exact ⟨ret, .put d get (Bool.eq_false_iff.mpr keep) valid steps⟩
        · cases run
    · cases run

/-- What a member writes back is a reference. -/
theorem departing_targets {v : Held} (stays : departing own v = false) : v.targets.isSome = true := by
  cases h : v.targets with
  | none => simp [departing, h] at stays
  | some => rfl

theorem refBind {v : Held} {ts : List Place} (targets : v.targets = some ts) (dest : ActId) (n : String) :
    RowEvent.ofWrite (write dest n) (Place.binding dest n) v =
      [.access (write dest n) none, .refBind (.binding dest n) ts v.support] := by
  simp [RowEvent.ofWrite, Place.binding, targets]

end HandBack
end Kernel
