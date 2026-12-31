module

public import Whitefoot.RowProgress

/-! # Following a row up to the last answer supplied by the machine -/

@[expose] public section


namespace Kernel.RowProgress
variable {T P I : Type} {tc : TypeCells T}

/-- Extra answers after the tape runs out may belong to the continuation. -/
def Accepts (tc : TypeCells T) : Tape T → List Held → Prop
  | a :: t, v :: vs => Kind.admitsAt tc a v ∧ Accepts tc t vs
  | _, _ => True

theorem acceptsRow {t : Tape T} {r : StrandReach} {row : Row P} {s : Store}
    (ans : RowAnswers tc r row t s) : Accepts tc t ((row.keyInputs r s).map Prod.snd) := by
  induction row generalizing t s with
  | read p k ih =>
    cases t with
    | nil => simp [Accepts]
    | cons a t =>
      rw [RowAnswers] at ans
      simp only [Row.keyInputs]
      split
      · rename_i v e g
        have h := ans v e g
        exact And.intro h.1 (ih v h.2)
      · trivial
  | consume p k m ih =>
    cases t with
    | nil => simp [Accepts]
    | cons a t =>
      rw [RowAnswers] at ans
      simp only [Row.keyInputs]
      split
      · rename_i v s' e g w
        have h := ans v s' e g w
        exact And.intro h.1 (ih v h.2)
      · trivial
  | write p v n ih =>
    rw [RowAnswers] at ans
    simp only [Row.keyInputs]
    split
    · exact ih (ans _ (by assumption) (by assumption))
    · simp [Accepts]
  | _ => simp [Row.keyInputs,Accepts]

theorem acceptsTest {t : Tape T} {holding : List ObjId} {test : Test} {s : Store}
    (ans : TestAnswers tc holding test t s) : Accepts tc t ((test.keyInputs holding s).map Prod.snd) := by
  induction test generalizing t with
  | read p k ih =>
    cases t with
    | nil => simp [Accepts]
    | cons a t =>
      rw [TestAnswers] at ans
      simp only [Test.keyInputs]
      split
      · trivial
      · rename_i v e g no
        have h := ans v no e g
        exact And.intro h.1 (ih v h.2)
      · trivial
  | _ => simp [Test.keyInputs,Accepts]

/-- A read without an answer stops before its continuation. The index
keeps all the possible dispatch continuations together. -/
inductive Follows (K : List Held → (I → Row P) → Prop) :
    List Held → (I → Row P) → Prop where
  | done {vs ev} : K vs ev → Follows K vs ev
  | read {vs p} {k : Held → I → Row P} :
      (∀ v rest, vs = v :: rest → Follows K rest (k v)) →
      Follows K vs (fun i => .read p fun v => k v i)
  | consume {vs p mark} {k : Held → I → Row P} :
      (∀ v rest, vs = v :: rest → Follows K rest (k v)) →
      Follows K vs (fun i => .consume p (fun v => k v i) mark)
  | write {vs p v n} : Follows K vs n → Follows K vs (fun i => .write p v (n i))
  | outside {vs why} : stuckOwner why ≠ some .typing → Follows K vs (fun _ => .outside why)

variable {vs : List Held} {K : List Held → (I → Row P) → Prop}

def Back (cond : List Held → Held → Prop) (vs : List Held) (ev : Unit → Row Held) :=
  ∃ v, ev () = Operand.back v ∧ cond vs v

theorem graft {cond : List Held → Held → Prop} {ev : Unit → Row Held}
    (run : Follows (Back cond) vs ev) (k : Held → I → Row P)
    (cont : ∀ taken rest v, vs = taken ++ rest → KeySite.replay (ev ()) taken = some v →
      cond rest v → Follows K rest (k v)) :
    Follows K vs (fun i => Operand.graft (fun v => k v i) (ev ())) := by
  induction run with
  | done h =>
    obtain ⟨v,eq,ok⟩ := h
    simp only [eq,Operand.back,Operand.graft]
    exact cont [] _ v rfl (by rw [eq]; rfl) ok
  | read h ih =>
    simp only [Operand.graft]
    apply Follows.read
    intro v rest e
    apply ih v rest e
    intro used left w eq replay
    exact cont (v :: used) left w (by rw [e,eq]; rfl) replay
  | consume h ih =>
    simp only [Operand.graft]
    apply Follows.consume
    intro v rest e
    apply ih v rest e
    intro used left w eq replay
    exact cont (v :: used) left w (by rw [e,eq]; rfl) replay
  | write h ih =>
    simp only [Operand.graft]
    exact .write (ih fun taken rest v eq e => cont taken rest v eq e)
  | outside h => simp only [Operand.graft]; exact .outside h

theorem bytes {t : Tape T} (ps : List Place) (k : Prelude.MapKey → I → Row P)
    (ok : Accepts tc (List.replicate ps.length (some .keyByte) ++ t) vs)
    (cont : ∀ used rest, vs = used ++ rest → used.length = ps.length → Accepts tc t rest →
      ∀ key : Prelude.MapKey, key.length = ps.length → Follows K rest (k key)) :
    Follows K vs (fun i => Row.readKeyBytes ps fun bs => k bs i) := by
  induction ps generalizing vs k with
  | nil => exact cont [] _ rfl rfl ok [] rfl
  | cons p ps ih =>
    simp only [Row.readKeyBytes]
    apply Follows.read
    intro v rest eq
    subst vs
    rw [List.length_cons,List.replicate_succ,List.cons_append,Accepts] at ok
    cases v with
    | ref | range => cases ok.1
    | owned v =>
      obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp
        (show (Prelude.KeySet.byte (some v)).isSome = true from ok.1)
      simp only [e]
      apply ih (fun bs => k (b :: bs)) ok.2
      intro used left eq len fits key size
      exact cont (.owned v :: used) left (by rw [eq]; rfl) (by simp [len]) fits
        (b :: key) (by simp [size])

end Kernel.RowProgress
