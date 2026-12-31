module

public import Whitefoot.SafetyProof.HostCut

@[expose] public section

namespace Kernel.MemberEntry.HostSource

/-- Replay only the reads and consumes of an operand row. The continuation
returns the original place and held values, before member relocation. -/
def observe (w : MemberAt) (a : ActId) {P : Type} : Row P → Row P
  | .read p k => .read (w.place a p) fun h => observe w a (k h)
  | .consume p k mark => .consume (w.place a p) (fun h => observe w a (k h)) mark
  | .finish c => .finish c
  | .outside why => .outside why
  | _ => .outside "unexpected write in host operands"

structure Cut where
  reach : StrandReach
  before : Store
  after : Store
  events : List RowEvent

abbrev Values := Place × List Held

def Gives (w : MemberAt) (a : ActId) (cut : Cut) (r : Row Values) (v : Values) : Prop :=
  execRow cut.reach (observe w a r) cut.before [] = .ok cut.after cut.events (.goto v)

private def Tracks (w : MemberAt) (a : ActId) (k : Values → Row SourcePt)
    (row : Row SourcePt) (values : Row Values) : Prop :=
  ∀ reach s acc t ev ctl, execRow reach (w.row a row) s acc = .ok t ev ctl →
    ∃ v u es, execRow reach (observe w a values) s acc = .ok u es (.goto v) ∧
      execRow reach (w.row a (k v)) u es = .ok t ev ctl

private theorem tracks (w : MemberAt) (a : ActId) (k : Values → Row SourcePt) :
    OperandRelation (Tracks w a k) where
  outside := by
    intro _ _ _ _ _ _ _ h
    simp [MemberAt.row, execRow] at h
  read := by
    intro p j l ih reach s acc t ev ctl h
    rw [MemberAt.row, execRow] at h
    split at h
    · rename_i v ok got
      obtain ⟨x,u,es,gave,ran⟩ := ih v reach s _ t ev ctl h
      exact ⟨x,u,es,by rw [observe, execRow, ok, got]; exact gave,ran⟩
    · cases h
  consume := by
    intro p j l mark ih reach s acc t ev ctl h
    rw [MemberAt.row, execRow] at h
    split at h
    · rename_i v s' ok got put
      obtain ⟨x,u,es,gave,ran⟩ := ih v reach s' _ t ev ctl h
      exact ⟨x,u,es,by rw [observe, execRow, ok, got, put]; exact gave,ran⟩
    · cases h

def operands (prm : RowParams) (src : Source) (a : ActId) (scope : List (String × String))
    (fuel : Nat) (ts : List Tree) (mode : Place ⊕ TargetUpdate)
    {P : Type} (k : Values → Row P) : Row P :=
  match mode with
  | .inl d => withAtoms prm src a scope fuel ts fun hs => k (d,hs)
  | .inr u => takeUpdated prm src a scope fuel u.place u.moves fun p v =>
      withAtoms prm src a scope fuel u.rest fun hs => k (p,v::hs)

theorem evaluated (w : MemberAt) (a : ActId) (prm : RowParams) (src : Source)
    (scope : List (String × String)) (fuel : Nat) (ts : List Tree) (mode : Place ⊕ TargetUpdate)
    (k : Values → Row SourcePt) {reach s t ev ctl}
    (h : execRow reach (w.row a (operands prm src a scope fuel ts mode k)) s [] = .ok t ev ctl) :
    ∃ v u es, Gives w a ⟨reach,s,u,es⟩ (operands prm src a scope fuel ts mode fun x => .finish (.goto x)) v ∧
      execRow reach (w.row a (k v)) u es = .ok t ev ctl := by
  have done (v : Values) : Tracks w a k (k v) (.finish (.goto v)) := by
    intro _ u es _ _ _ ran
    exact ⟨v,u,es,by rw [observe, execRow],ran⟩
  have rel : Tracks w a k (operands prm src a scope fuel ts mode k)
      (operands prm src a scope fuel ts mode fun x => .finish (.goto x)) := by
    have r := tracks w a k
    cases mode with
    | inl d => exact r.atoms _ _ _ _ _ _ _ _ fun hs => done (d,hs)
    | inr u =>
      unfold operands takeUpdated
      refine (r.operands prm src a scope fuel).2.1 _ _ _ fun q => ?_
      split
      · exact r.consume _ _ fun v => r.atoms _ _ _ _ _ _ _ _ fun hs => done (_,v::hs)
      · exact r.read _ fun v => r.atoms _ _ _ _ _ _ _ _ fun hs => done (_,v::hs)
  exact rel reach s [] t ev ctl h

private def Returns (w : MemberAt) (act : ActId) (r : StrandReach) (P : Values → Prop)
    (row : Row Values) (_ : Row Values) : Prop :=
  ∀ s acc t ev v, execRow r (observe w act row) s acc = .ok t ev (.goto v) → P v

private theorem returns (w : MemberAt) (act : ActId) (r : StrandReach) (P : Values → Prop) :
    OperandRelation (Returns w act r P) where
  outside := by
    intro _ _ _ _ _ _ h
    simp [observe,execRow] at h
  read := by
    intro p k l ih s acc t ev v h
    rw [observe,execRow] at h
    split at h
    · exact ih _ _ _ _ _ _ h
    · cases h
  consume := by
    intro p k l mark ih s acc t ev v h
    rw [observe,execRow] at h
    split at h
    · exact ih _ _ _ _ _ _ h
    · cases h

/-- A direct call returns to its named binding. A moving update already
exercised write authority when it took the first argument. -/
theorem Gives.destination {w : MemberAt} {a : ActId} {cut : Cut} {d : Place} {hs : List Held}
    {prm : RowParams} {src : Source} {scope : List (String × String)} {fuel : Nat} {ts : List Tree}
    {mode : Place ⊕ TargetUpdate}
    (gave : Gives w a cut (operands prm src a scope fuel ts mode fun x => .finish (.goto x)) (d,hs)) :
    match mode with
    | .inl p => d = p
    | .inr u => u.moves = true →
      ({kind := .write, place := (w.place a d).redirectBy cut.reach.redirect} : Access).admitted
        cut.reach.writeHolding = true := by
  have atoms (P : Values → Prop) (args : List Tree) (k : List Held → Values)
      (ok : ∀ xs, P (k xs)) :
      Returns w a cut.reach P (withAtoms prm src a scope fuel args fun xs => .finish (.goto (k xs)))
        (withAtoms prm src a scope fuel args fun xs => .finish (.goto (k xs))) := by
    apply (returns w a cut.reach P).atoms
    intro xs s acc t ev v h
    rw [observe,execRow] at h
    cases h
    exact ok xs
  cases mode with
  | inl p =>
    exact atoms (fun v => v.1 = p) ts (fun xs => (p,xs)) (fun _ => rfl) _ _ _ _ _ gave
  | inr u =>
    intro moves
    let P : Values → Prop := fun v =>
      ({kind := .write, place := (w.place a v.1).redirectBy cut.reach.redirect} : Access).admitted
        cut.reach.writeHolding = true
    let row := operands prm src a scope fuel ts (.inr u) fun x => .finish (.goto x)
    have result : Returns w a cut.reach P row row := by
      unfold row operands takeUpdated
      apply ((returns w a cut.reach P).operands prm src a scope fuel).2.1
      intro q
      rw [ite_eq_left moves]
      intro s acc t ev v h
      rw [observe,execRow] at h
      split at h
      · rename_i old next ok got put
        apply atoms P u.rest (fun xs => (q.place,old::xs)) _ _ _ _ _ _ h
        intro xs
        have perm := (Bool.and_eq_true_iff.mp ok).2
        unfold P
        simp only [Access.admitted] at perm ⊢
        cases e : ((w.place a q.place).redirectBy cut.reach.redirect).root <;> rw [e] at perm <;> exact perm
      · cases h
    exact result _ _ _ _ _ gave

end Kernel.MemberEntry.HostSource
