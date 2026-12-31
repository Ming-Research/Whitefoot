module

public import Whitefoot.ConcurrencyProof.HeldRows

/-! # A row that goes on from what a reference parameter holds

A function a member calls reaches an accumulated cell through a reference
parameter: its row reads the parameter, and goes on from the place that reference
names. Over runs that differ at cells and temporaries the parameter holds the same
in each. Where the row does not write it, the row runs as the one that goes on from
that value whatever the read gives (`settle`, `settle_run`). Such a read then only
adds one record, before a value is taken (`Gives.led`) or after it (`Gives.after`).

Nothing here formalizes a sentence of the specification: it is proof machinery
for the comparison of runs in part L12 (#2186).
-/

@[expose] public section


namespace Kernel
namespace Varied

variable {mask : Root → Bool}

open MoreHandles FrameStep Operand

variable {Q : Type}

/-! ## Reads of what is known -/

/-- The row, where each read of the place `P` goes on from the value `h`. -/
def settle (P : Place) (h : Held) : Row Q → Row Q
  | .read p k => if p = P then .read p fun _ => settle P h (k h) else .read p fun v => settle P h (k v)
  | .consume p k mark => .consume p (fun v => settle P h (k v)) mark
  | .write p v n => .write p v (settle P h n)
  | .claim p u k => .claim p u fun v => settle P h (k v)
  | .outside why => .outside why
  | .finish c => .finish c

/-- No record is a write at the root `q`. -/
def Leaves (q : Root) (evs : List RowEvent) : Prop :=
  ∀ a ∈ RowEvent.accesses evs, a.writes = true → a.place.root ≠ q

section Run

variable {r : StrandReach} {s s' : Store} {acc es evs : List RowEvent} {ctl : Control Q} {P : Place} {h : Held}
  {act : ActId} {x : String}

theorem execRow_mem {R : Row Q} {a : Access} (ok : execRow r R s (acc ++ es) = .ok s' evs ctl)
    (mem : a ∈ RowEvent.accesses es) : a ∈ RowEvent.accesses evs := by
  obtain ⟨more, eq, _⟩ := execRow_after R ok
  rw [eq]
  unfold RowEvent.accesses at mem ⊢
  rw [List.filterMap_append, List.filterMap_append]
  exact List.mem_append_left _ (List.mem_append_right _ mem)

theorem access_ofWrite (a : Access) (p : Place) (v : Held) : a ∈ RowEvent.accesses (RowEvent.ofWrite a p v) := by
  unfold RowEvent.ofWrite
  split <;> simp [RowEvent.accesses]

theorem root?_put {p : Place} {w : Option Held} {q : Root} (put : s.put p w = some s') (ne : p.root ≠ q) :
    s'.root? q = s.root? q := by
  obtain ⟨v, rfl⟩ := put_is put
  exact Store.root?_setRoot_other _ _ (Ne.symm ne)

/-- A row that leaves what the binding at `P` holds runs as the one that goes on
from that value. -/
theorem settle_run (at_ : P.redirectBy r.redirect = .binding act x) (R : Row Q) {s : Store} {acc : List RowEvent}
    (here : s.root? (.binding act x) = some h) (leaves : Leaves (.binding act x) evs) :
    execRow r (settle P h R) s acc = .ok s' evs ctl ↔ execRow r R s acc = .ok s' evs ctl := by
  induction R generalizing s acc with
  | read p k ih =>
    by_cases e : p = P
    · subst e
      have g : s.get? (p.redirectBy r.redirect) = some h := by
        rw [at_]
        exact here
      simp only [settle, ↓reduceIte]
      cases d : ({ kind := .read, place := p.redirectBy r.redirect } : Access).defined s r.holding with
      | false => constructor <;> intro ok <;> simp [execRow, d] at ok
      | true =>
        constructor <;> intro ok <;> simp only [execRow, d, g] at ok ⊢
        · exact (ih h here).1 ok
        · exact (ih h here).2 ok
    · simp only [settle, e, ↓reduceIte]
      constructor <;> intro ok
      · simp only [execRow] at ok
        split at ok <;> try contradiction
        rename_i d g
        simp only [execRow, d, g]
        exact (ih _ here).1 ok
      · simp only [execRow] at ok
        split at ok <;> try contradiction
        rename_i d g
        simp only [execRow, d, g]
        exact (ih _ here).2 ok
  | consume p k mark ih =>
    simp only [settle]
    constructor <;> intro ok
    · simp only [execRow] at ok
      split at ok <;> try contradiction
      rename_i d g w
      simp only [execRow, d, g, w]
      have ne := leaves { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark }
        (execRow_mem ok (by simp [RowEvent.accesses])) rfl
      exact (ih _ ((root?_put w ne).trans here)).1 ok
    · simp only [execRow] at ok
      split at ok <;> try contradiction
      rename_i d g w
      simp only [execRow, d, g, w]
      have ne := leaves { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark }
        (execRow_mem ok (by simp [RowEvent.accesses])) rfl
      exact (ih _ ((root?_put w ne).trans here)).2 ok
  | write p v n ih =>
    simp only [settle]
    constructor <;> intro ok
    · simp only [execRow] at ok
      split at ok <;> try contradiction
      rename_i d w
      simp only [execRow, d, w]
      have ne := leaves { kind := .write, place := p.redirectBy r.redirect } (execRow_mem ok (access_ofWrite _ _ _)) rfl
      exact (ih ((root?_put w ne).trans here)).1 ok
    · simp only [execRow] at ok
      split at ok <;> try contradiction
      rename_i d w
      simp only [execRow, d, w]
      have ne := leaves { kind := .write, place := p.redirectBy r.redirect } (execRow_mem ok (access_ofWrite _ _ _)) rfl
      exact (ih ((root?_put w ne).trans here)).2 ok
  | claim p u k ih =>
    simp only [settle]
    constructor <;> intro ok
    · simp only [execRow] at ok
      split at ok <;> try contradiction
      rename_i d g
      split at ok
      · rename_i same
        simp only [execRow, d, g, same]
        exact (ih _ here).1 ok
      · rename_i new
        split at ok <;> try contradiction
        rename_i w
        simp only [execRow, d, g, new, w]
        have ne := leaves { kind := .write, place := p.redirectBy r.redirect, claim := true }
          (execRow_mem ok (by simp [RowEvent.accesses])) rfl
        exact (ih _ ((root?_put w ne).trans here)).1 ok
    · simp only [execRow] at ok
      split at ok <;> try contradiction
      rename_i d g
      split at ok
      · rename_i same
        simp only [execRow, d, g, same]
        exact (ih _ here).2 ok
      · rename_i new
        split at ok <;> try contradiction
        rename_i w
        simp only [execRow, d, g, new, w]
        have ne := leaves { kind := .write, place := p.redirectBy r.redirect, claim := true }
          (execRow_mem ok (by simp [RowEvent.accesses])) rfl
        exact (ih _ ((root?_put w ne).trans here)).2 ok
  | outside why => exact Iff.rfl
  | finish c => exact Iff.rfl

end Run

/-! ## Through the parts of a row -/

theorem settle_graft {P : Place} {h : Held} (k : Held → Row Q) (R : Row Held) :
    settle P h (graft k R) = graft (fun v => settle P h (k v)) (settle P h R) := by
  induction R with
  | read p g ih =>
    by_cases e : p = P
    · simp only [graft, settle, e, ↓reduceIte, ih]
    · simp only [graft, settle, e, ↓reduceIte, ih]
  | consume p g mark ih => simp only [graft, settle, ih]
  | write p v n ih => simp only [graft, settle, ih]
  | claim p u g ih => simp only [graft, settle, ih]
  | outside why => rfl
  | finish c => cases c <;> rfl

theorem settle_operated {P : Place} {h : Held} {left : Bool} {eval : List Owned → Except String Owned}
    {k : Held → Row Q} (o v : Held) :
    settle P h (operated left eval k o v) = operated left eval (fun u => settle P h (k u)) o v := by
  unfold operated
  split
  · unfold fromResult
    split <;> rfl
  · rfl

theorem graft_graft (k : Held → Row Q) (g : Held → Row Held) (R : Row Held) :
    graft k (graft g R) = graft (fun v => graft k (g v)) R := by
  induction R with
  | read p f ih => simp only [graft, ih]
  | consume p f mark ih => simp only [graft, ih]
  | write p v n ih => simp only [graft, ih]
  | claim p u f ih => simp only [graft, ih]
  | outside why => rfl
  | finish c => cases c <;> rfl

/-! ## The value a row takes -/

section Gives

variable {ι : Type} {V : Root → Bool} {r : StrandReach} {s s' : Store} {t : ι → Store} {evs : List RowEvent}
  {ctl : Control Q} {whole : Row Q} {k k' : Held → Row Q} {b : Owned} {v : ι → Owned} {P : Place} {act : ActId}
  {x : String} {w : Held}

/-- A read before the row, of a binding at which the runs agree. -/
theorem Gives.led (gives : Gives mask r V s t whole k b v s' evs ctl) (at_ : P.redirectBy r.redirect = .binding act x)
    (free : V (.binding act x) = false) (begun : s.acts.contains act = true)
    (here : s.root? (.binding act x) = some w) (alike : ∀ i, ∃ ks ls, Alike mask V ks ls s (t i)) :
    Gives mask r V s t (.read P fun _ => whole) k b v s'
      ([.access { kind := .read, place := .binding act x } none] ++ evs) ctl := by
  intro i
  obtain ⟨s₁, t₁, before, same, ordered, left, right, ok, run⟩ := gives i
  obtain ⟨ks, ls, al⟩ := alike i
  obtain ⟨more, rfl, all⟩ := execRow_after _ ok
  refine ⟨s₁, t₁, [.access { kind := .read, place := .binding act x } none] ++ before, same, ordered, left, right,
    (all _).trans (by rw [List.append_assoc]), fun z go => ?_⟩
  obtain ⟨more', eq, all'⟩ := execRow_after _ go
  have one : more' = more := by
    rw [List.append_assoc] at eq
    exact (List.append_cancel_left (List.append_cancel_left eq)).symm
  subst one
  obtain ⟨last, eq', all''⟩ := execRow_after _ (run z (all' before))
  refine (run_read (k := fun _ => whole) at_ (by rw [al.acts]; exact begun) ((al.root free).trans here)).trans ?_
  exact (all'' _).trans (congrArg (fun l => RowResult.ok z
    ([.access { kind := .read, place := .binding act x } none] ++ l) ctl) eq'.symm)

/-- A read once the row has the value, of a binding at which the runs agree. -/
theorem Gives.after (gives : Gives mask r V s t whole k b v s' evs ctl)
    (same : ∀ u, k (.owned u) = .read P fun _ => k' (.owned u)) (at_ : P.redirectBy r.redirect = .binding act x)
    (free : V (.binding act x) = false) : Gives mask r V s t whole k' b v s' evs ctl := by
  intro i
  obtain ⟨s₁, t₁, before, alike, ordered, left, right, ok, run⟩ := gives i
  have al := alikeOf alike ordered
  rw [same] at ok
  obtain ⟨begun, h, held, rest⟩ := of_read at_ ok
  refine ⟨s₁, t₁, _, alike, ordered, left, right, rest, fun z go => run z ?_⟩
  rw [same]
  exact (run_read at_ (by rw [al.acts]; exact begun) ((al.root free).trans held)).trans go

/-- A row that goes on from what such a binding holds, and leaves it. -/
theorem Gives.settled (gives : Gives mask r V s t (settle P w whole) k b v s' evs ctl)
    (at_ : P.redirectBy r.redirect = .binding act x) (free : V (.binding act x) = false)
    (here : s.root? (.binding act x) = some w) (leaves : Leaves (.binding act x) evs)
    (alike : ∀ i, ∃ ks ls, Alike mask V ks ls s (t i)) : Gives mask r V s t whole k b v s' evs ctl := by
  intro i
  obtain ⟨s₁, t₁, before, same, ordered, left, right, ok, run⟩ := gives i
  obtain ⟨ks, ls, al⟩ := alike i
  exact ⟨s₁, t₁, before, same, ordered, left, right, ok,
    fun z go => (settle_run at_ whole ((al.root free).trans here) leaves).1 (run z go)⟩

end Gives

end Varied
end Kernel
