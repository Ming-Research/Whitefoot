import Whitefoot.ReferenceHomes

/-! # Ordinary rows and reference output lifetimes

Check each written binding after relocating the row into its member.
Evaluation of an operand can take a value out of the store. Only a
write can introduce a new reference at an output binding. -/

namespace Kernel.ReferenceRoots

def relocated (inside : Option MemberAt) (a : ActId) (row : Row SourcePt) : Row SourcePt :=
  match inside with
  | none => row
  | some v => v.row a row

def Keeps (code : SiteCode) (inside : Option MemberAt) (a : ActId) (row : Row SourcePt) : Prop :=
  ∀ {reach : StrandReach} {s t : Store} {acc evs : List RowEvent} {ctl : Control SourcePt},
    reach.redirect = [] → Stored code s →
    execRow reach (relocated inside a row) s acc = .ok t evs ctl → Stored code t

namespace Keeps

variable {code : SiteCode} {inside : Option MemberAt} {a : ActId}
  {k : Held → Row SourcePt} {p : Place} {mark : Bool}

theorem outside (why : String) : Keeps code inside a (.outside why) := by
  intro _ _ _ _ _ _ _ _ row
  cases inside <;> cases row

theorem finish (c : Control SourcePt) : Keeps code inside a (.finish c) := by
  intro _ _ _ _ _ _ _ before row
  cases inside with
  | none => cases row; exact before
  | some v => cases c <;> cases row <;> exact before

theorem read (rest : ∀ h, Keeps code inside a (k h)) :
    Keeps code inside a (.read p k) := by
  intro reach s t acc evs ctl direct before row
  cases inside <;> simp only [relocated, MemberAt.row, execRow] at row
  all_goals
    split at row
    · rename_i h _ _
      exact rest h direct before row
    · cases row

theorem consume (rest : ∀ h, Keeps code inside a (k h)) :
    Keeps code inside a (.consume p k mark) := by
  intro reach s t acc evs ctl direct before row
  cases inside <;> simp only [relocated, MemberAt.row, execRow] at row
  all_goals
    split at row
    · rename_i h u _ _ put
      have kept : Stored code u := before.put put (by intro _ _ _ _ _ _ eq; cases eq)
      exact rest h direct kept row
    · cases row

theorem write {r : String} {h : Held} {next : Row SourcePt}
    (safe : Output code r → External (match inside with
      | none => h
      | some v => v.held a h))
    (rest : Keeps code inside a next) :
    Keeps code inside a (.write (.binding a r) h next) := by
  intro reach s t acc evs ctl direct before row
  have moved : relocated inside a (.write (.binding a r) h next) =
      .write (.binding (homeIn inside a r) r)
        (match inside with | none => h | some v => v.held a h) (relocated inside a next) := by
    cases inside <;> simp [relocated, MemberAt.row, MemberAt.place, Place.binding, homeIn]
  rw [moved] at row
  simp only [execRow, direct] at row
  split at row
  · rename_i u _ put
    refine rest direct (before.put put ?_) row
    intro _ b name eq out value same
    change Root.binding (homeIn inside a r) r = .binding b name at eq
    cases eq
    cases same
    exact safe out
  · cases row

private theorem operands : OperandRelation (fun (row _ : Row SourcePt) => Keeps code inside a row) where
  outside := fun why => outside why
  read := fun _ _ _ h => read h
  consume := fun _ _ _ _ h => consume h

variable {prm : RowParams} {src : Source} {scope : List (String × String)} {fuel : Nat}

theorem atom {n : Tree} (rest : ∀ h, Keeps code inside a (k h)) :
    Keeps code inside a (withAtom prm src a scope fuel n k) :=
  ((operands (code := code) (inside := inside) (a := a)).operands prm src a scope fuel).1 n k k rest

theorem atoms {ns : List Tree} {cont : List Held → Row SourcePt}
    (rest : ∀ hs, Keeps code inside a (cont hs)) :
    Keeps code inside a (withAtoms prm src a scope fuel ns cont) :=
  (operands (code := code) (inside := inside) (a := a)).atoms prm src a scope fuel ns cont cont rest

#print axioms write
#print axioms atom
#print axioms atoms

end Keeps
end Kernel.ReferenceRoots
