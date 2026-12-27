import Whitefoot.ConcurrencyProof.OperandRows
import Whitefoot.ConcurrencyProof.VariedStore

/-! # A row that accumulates a cell, from two values of it

[PAR-4] lets a member write a cell by one operation over its old value and an
operand that reads no cell. The row of such a statement evaluates both, reads the
cell again as the value the assignment displaces, keeps that in a temporary and
writes the result (`accRow`). From two stores that differ at the cells alone it
makes the same accesses and goes on alike; the operand is one value `d` in both,
and each cell is left as the operation makes it of its own old value and `d`
(`accRow_alike`). The temporary then differs too, until its release.

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L2's rows for #2186, which proves of a derived site what
`CellsAccumulate` and `MemberSite.Contributions` ask.
-/

namespace Kernel
namespace Varied

open MoreHandles FrameStep Operand

/-! ## The varied roots of a store -/

section Roots

variable {V W : Root → Bool} {s t : Store} {r : Root}

theorem root?_varied (s : Store) (h : V r = true) :
    s.root? r = ((goneRoots V s).find? (·.1 == r)).map (·.2) := by
  unfold Store.root? goneRoots
  congr 1
  induction s.roots with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x.1 = r
    · have here : (x.1 == r) = true := by rw [e]; exact beq_self_eq_true r
      rw [List.filter_cons_of_pos (by rw [e]; exact h), List.find?_cons_of_pos (by exact here),
        List.find?_cons_of_pos (by exact here)]
    · have other : ¬ (x.1 == r) = true := fun q => e (eq_of_beq q)
      rw [List.find?_cons_of_neg (by exact other), ih]
      by_cases g : V x.1 = true
      · rw [List.filter_cons_of_pos (by exact g), List.find?_cons_of_neg (by exact other)]
      · rw [List.filter_cons_of_neg (by exact g)]

theorem setRoot_varied (s : Store) (h : V r = true) (w : Option Held) :
    (s.setRoot r w).without V = s.without V := by
  have rest : (s.roots.filter (·.1 != r)).filter (fun x => !V x.1) = s.roots.filter fun x => !V x.1 := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    by_cases e : x.1 = r
    · rw [e, h]
      rfl
    · simp [e]
  cases w with
  | none => exact congrArg (fun l => ({ s with roots := l } : Store)) rest
  | some w =>
    refine congrArg (fun l => ({ s with roots := l } : Store)) ?_
    show ((r, w) :: s.roots.filter (·.1 != r)).filter (fun x => !V x.1) = _
    rw [List.filter_cons_of_neg (by simp [h])]
    exact rest

theorem without_wider (s : Store) (wider : ∀ r, V r = true → W r = true) : (s.without V).without W = s.without W := by
  refine congrArg (fun l => ({ s with roots := l } : Store)) ?_
  show (s.roots.filter fun x => !V x.1).filter (fun x => !W x.1) = _
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  cases v : V x.1 with
  | false => simp
  | true => simp [wider _ v]

/-- Two stores that are one apart from `V`. -/
theorem alikeOf (h : s.without V = t.without V) (ordered : order t = order s) :
    Alike V (goneRoots V s) (goneRoots V t) s t := ⟨h, rfl, rfl, ordered⟩

theorem sameWider (h : s.without V = t.without V) (wider : ∀ r, V r = true → W r = true) :
    s.without W = t.without W := by
  rw [← without_wider s wider, h, without_wider t wider]

/-- What an operation that keeps the varied roots leaves at one. -/
theorem kept_left {ks ls : List (Root × Held)} {s' t' : Store} (h : Alike V ks ls s t) (h' : Alike V ks ls s' t')
    (at_ : V r = true) : s'.root? r = s.root? r := by
  rw [root?_varied s' at_, root?_varied s at_, h.left, h'.left]

theorem kept_right {ks ls : List (Root × Held)} {s' t' : Store} (h : Alike V ks ls s t) (h' : Alike V ks ls s' t')
    (at_ : V r = true) : t'.root? r = t.root? r := by
  rw [root?_varied t' at_, root?_varied t at_, h.right, h'.right]

end Roots

/-! ## Reads and writes of whole bindings -/

section Whole

variable {Q : Type} {r : StrandReach} {s s' : Store} {acc evs : List RowEvent} {ctl : Control Q} {p : Place}
  {act : ActId} {x : String}

theorem whole_exists (s : Store) (act : ActId) (x : String) :
    s.placeExists (.binding act x) = s.acts.contains act := by
  simp [Store.placeExists, Place.binding, Store.rootExists]

theorem setRoot_acts (s : Store) (r : Root) (w : Option Held) : (s.setRoot r w).acts = s.acts := by
  cases w <;> rfl

theorem whole_defined (a : Access) (hs : List ObjId) (at_ : a.place = .binding act x) :
    a.defined s hs = (s.acts.contains act && (a.kind == .write || (s.root? (.binding act x)).isSome)) := by
  have admits : a.admitted hs = true := by
    unfold Access.admitted
    rw [at_]
    rfl
  have held : s.holds (.binding act x) = (s.root? (.binding act x)).isSome := rfl
  unfold Access.defined
  rw [admits, at_, whole_exists, held, Bool.and_true]

theorem run_read {k : Held → Row Q} {h : Held} (at_ : p.redirectBy r.redirect = .binding act x)
    (begun : s.acts.contains act = true) (here : s.root? (.binding act x) = some h) :
    execRow r (.read p k) s acc =
      execRow r (k h) s (acc ++ [.access { kind := .read, place := .binding act x } none]) := by
  have d : ({ kind := .read, place := .binding act x } : Access).defined s r.holding = true := by
    rw [whole_defined _ _ rfl, begun, here]
    rfl
  have g : s.get? (.binding act x) = some h := here
  simp only [execRow, at_, d, g]

theorem of_read {k : Held → Row Q} (at_ : p.redirectBy r.redirect = .binding act x)
    (ok : execRow r (.read p k) s acc = .ok s' evs ctl) :
    s.acts.contains act = true ∧ ∃ h, s.root? (.binding act x) = some h ∧
      execRow r (k h) s (acc ++ [.access { kind := .read, place := .binding act x } none]) = .ok s' evs ctl := by
  simp only [execRow] at ok
  split at ok <;> try contradiction
  rename_i h d g
  rw [whole_defined _ _ at_] at d
  rw [at_] at g ok
  exact ⟨((Bool.and_eq_true _ _).mp d).1, h, g, ok⟩

theorem run_write {n : Row Q} {v : Owned} (at_ : p.redirectBy r.redirect = .binding act x)
    (begun : s.acts.contains act = true) :
    execRow r (.write p (.owned v) n) s acc =
      execRow r n (s.setRoot (.binding act x) (some (.owned v)))
        (acc ++ [.access { kind := .write, place := .binding act x } none]) := by
  have d : ({ kind := .write, place := .binding act x } : Access).defined s r.writeHolding = true := by
    rw [whole_defined _ _ rfl, begun]
    rfl
  have put : s.put (.binding act x) (some (.owned v)) = some (s.setRoot (.binding act x) (some (.owned v))) := rfl
  simp only [execRow, at_, d, put]
  rfl

theorem of_write {n : Row Q} {v : Held} (at_ : p.redirectBy r.redirect = .binding act x)
    (ok : execRow r (.write p v n) s acc = .ok s' evs ctl) : s.acts.contains act = true := by
  simp only [execRow] at ok
  split at ok <;> try contradiction
  rename_i d _
  rw [whole_defined _ _ at_] at d
  exact ((Bool.and_eq_true _ _).mp d).1

end Whole

/-! ## The row -/

/-- The end of an assignment over a held value: read the value the target `T`
holds, keep it at `O`, write the new one, and go on [WIN-4]. `hold` is what a
member's row makes of a value it writes; it leaves an owned one. -/
def displace {Q : Type} (hold : Held → Held) (T O : Place) (C : Control Q) (v : Held) : Row Q :=
  .read T fun o => .write O (hold o) (.write T v (.finish C))

/-- Go on from the value a row of the operation table gives for the old value and
the operand, in the order they are written in. -/
def operated {Q : Type} (left : Bool) (eval : List Owned → Except String Owned) (k : Held → Row Q) (o h : Held) :
    Row Q :=
  match ownedAll (if left then [o, h] else [h, o]) with
  | some vs => fromResult (eval vs) k
  | none => .outside "an operation on a reference"

/-- The row of an assignment that writes the target `T` the value of one
operation over its old value and an operand, whose own row is `E`. -/
def accRow {Q : Type} (left : Bool) (eval : List Owned → Except String Owned) (T : Place) (E : Row Held)
    (k : Held → Row Q) : Row Q :=
  if left then .read T fun o => graft (operated true eval k o) E
  else graft (fun h => .read T fun o => operated false eval k o h) E

/-- The old value and the operand as they are written. -/
def pairOf (left : Bool) (u d : Owned) : List Owned := if left then [u, d] else [d, u]

theorem operated_ok {Q : Type} {r : StrandReach} {left : Bool} {eval : List Owned → Except String Owned}
    {k : Held → Row Q} {u : Owned} {h : Held} {s s' : Store} {acc evs : List RowEvent} {ctl : Control Q}
    (ok : execRow r (operated left eval k (.owned u) h) s acc = .ok s' evs ctl) :
    ∃ d v, h = .owned d ∧ eval (pairOf left u d) = .ok v ∧ execRow r (k (.owned v)) s acc = .ok s' evs ctl := by
  cases h with
  | owned d =>
    refine ⟨d, ?_⟩
    have pair : ownedAll (if left then [.owned u, .owned d] else [.owned d, .owned u]) = some (pairOf left u d) := by
      cases left <;> rfl
    unfold operated at ok
    rw [pair] at ok
    dsimp only at ok
    cases got : eval (pairOf left u d) with
    | error why =>
      rw [got] at ok
      cases ok
    | ok v =>
      rw [got] at ok
      exact ⟨v, rfl, rfl, ok⟩
  | ref p ks =>
    exfalso
    cases left <;> exact absurd ok (by simp [operated, ownedAll, execRow])
  | range b es ks =>
    exfalso
    cases left <;> exact absurd ok (by simp [operated, ownedAll, execRow])

theorem operated_run {Q : Type} {left : Bool} {eval : List Owned → Except String Owned}
    {k : Held → Row Q} {u d v : Owned} (got : eval (pairOf left u d) = .ok v) :
    operated left eval k (.owned u) (.owned d) = k (.owned v) := by
  have pair : ownedAll (if left then [.owned u, .owned d] else [.owned d, .owned u]) = some (pairOf left u d) := by
    cases left <;> rfl
  unfold operated
  rw [pair]
  dsimp only
  rw [got]
  rfl

/-- What a row records does not depend on what was recorded before it. -/
theorem execRow_after {Q : Type} {r : StrandReach} (R : Row Q) {s s' : Store} {acc evs : List RowEvent}
    {ctl : Control Q} (ok : execRow r R s acc = .ok s' evs ctl) :
    ∃ more, evs = acc ++ more ∧ ∀ acc', execRow r R s acc' = .ok s' (acc' ++ more) ctl := by
  induction R generalizing s acc with
  | read p k ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i d g
    obtain ⟨more, eq, all⟩ := ih _ ok
    exact ⟨_, by rw [eq, List.append_assoc], fun acc' => by simp only [execRow, d, g]; rw [all, List.append_assoc]⟩
  | consume p k mark ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i d g w
    obtain ⟨more, eq, all⟩ := ih _ ok
    exact ⟨_, by rw [eq, List.append_assoc], fun acc' => by simp only [execRow, d, g, w]; rw [all, List.append_assoc]⟩
  | write p v n ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i d w
    obtain ⟨more, eq, all⟩ := ih ok
    exact ⟨_, by rw [eq, List.append_assoc], fun acc' => by simp only [execRow, d, w]; rw [all, List.append_assoc]⟩
  | claim p u k ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i d g
    split at ok
    · rename_i same
      obtain ⟨more, eq, all⟩ := ih _ ok
      exact ⟨_, by rw [eq, List.append_assoc],
        fun acc' => by simp only [execRow, d, g, same]; rw [all, List.append_assoc]⟩
    · rename_i new
      split at ok <;> try contradiction
      rename_i w
      obtain ⟨more, eq, all⟩ := ih _ ok
      exact ⟨_, by rw [eq, List.append_assoc],
        fun acc' => by simp only [execRow, d, g, new, w]; rw [all, List.append_assoc]⟩
  | outside why => cases ok
  | finish c =>
    simp only [execRow, RowResult.ok.injEq] at ok
    obtain ⟨rfl, rfl, rfl⟩ := ok
    exact ⟨[], (List.append_nil _).symm, fun acc' => by simp only [execRow, List.append_nil]⟩

/-- A row begins and ends no activation. -/
theorem execRow_acts {Q : Type} {r : StrandReach} (R : Row Q) {s s' : Store} {acc evs : List RowEvent}
    {ctl : Control Q} (ok : execRow r R s acc = .ok s' evs ctl) : s'.acts = s.acts := by
  have put : ∀ {s t : Store} {p : Place} {w : Option Held}, s.put p w = some t → t.acts = s.acts := by
    intro s t p w made
    obtain ⟨v, rfl⟩ := put_is made
    exact setRoot_acts _ _ _
  induction R generalizing s acc with
  | read p k ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    exact ih _ ok
  | consume p k mark ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i w
    exact (ih _ ok).trans (put w)
  | write p v n ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i w
    exact (ih ok).trans (put w)
  | claim p u k ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    split at ok
    · exact ih _ ok
    · split at ok <;> try contradiction
      rename_i w
      exact (ih _ ok).trans (put w)
  | outside why => cases ok
  | finish c =>
    simp only [execRow, RowResult.ok.injEq] at ok
    rw [ok.1]

section Alike

variable {Q : Type} {V : Root → Bool} {ks ls : List (Root × Held)} {r : StrandReach} {left : Bool}
  {eval : List Owned → Except String Owned} {T : Place} {E : Row Held} {s s' t : Store} {acc evs : List RowEvent}
  {ctl : Control Q} {act : ActId} {x : String} {u : Owned}

/-- The operand's part of the row leaves the cell's value and gives the operand
`d`; the rest goes on from the operation's value. -/
theorem of_accRow {k : Held → Row Q} (al : Alike V ks ls s t) (at_ : T.redirectBy r.redirect = .binding act x)
    (cell : V (.binding act x) = true) (here : s.root? (.binding act x) = some (.owned u))
    (quiet : ∀ s' evs ctl, execRow r E s [] = .ok s' evs ctl → ∀ a ∈ RowEvent.accesses evs, V a.place.root = false)
    (ok : execRow r (accRow left eval T E k) s acc = .ok s' evs ctl) :
    ∃ d v s₁ t₁ more, Alike V ks ls s₁ t₁ ∧ s₁.acts.contains act = true ∧ eval (pairOf left u d) = .ok v ∧
      execRow r (k (.owned v)) s₁ (acc ++ more) = .ok s' evs ctl ∧
      (∃ s₂ mid, execRow r E s [] = .ok s₂ mid (.goto (.owned d))) ∧
      ∀ u' v' : Owned, t.root? (.binding act x) = some (.owned u') → eval (pairOf left u' d) = .ok v' →
        execRow r (accRow left eval T E k) t acc = execRow r (k (.owned v')) t₁ (acc ++ more) := by
  -- The operand from both stores.
  have both : ∀ {acc' : List RowEvent} {s₁ : Store} {mid : List RowEvent} {h : Held},
      execRow r E s acc' = .ok s₁ mid (.goto h) →
      ∃ t₁ more, mid = acc' ++ more ∧ Alike V ks ls s₁ t₁ ∧
        execRow r E t acc' = .ok t₁ (acc' ++ more) (.goto h) ∧ ∃ s₂ mid, execRow r E s [] = .ok s₂ mid (.goto h) := by
    intro acc' s₁ mid h run
    obtain ⟨more, eq, all⟩ := execRow_after E run
    have alone := all []
    obtain ⟨t₁, run', al₁⟩ := al.row E alone (quiet _ _ _ alone)
    obtain ⟨more', eq', all'⟩ := execRow_after E run'
    have same : more' = more := by simpa using eq'.symm
    subst same
    exact ⟨t₁, more', eq, al₁, all' acc', _, _, alone⟩
  cases left with
  | true =>
    simp only [accRow, ↓reduceIte] at ok ⊢
    obtain ⟨begun, o, held, rest⟩ := of_read at_ ok
    cases here.symm.trans held
    obtain ⟨s₁, mid, h, run, rest⟩ := of_execRow_graft rest
    obtain ⟨t₁, more, eq, al₁, run', value⟩ := both run
    obtain ⟨d, v, rfl, got, rest⟩ := operated_ok rest
    have begun₁ : s₁.acts.contains act = true := by
      rw [execRow_acts E run]
      exact begun
    refine ⟨d, v, s₁, t₁, .access { kind := .read, place := .binding act x } none :: more, al₁, begun₁, got, ?_, value,
      ?_⟩
    · rw [eq, List.append_assoc] at rest
      exact rest
    · intro u' v' here' got'
      rw [run_read at_ (by rw [al.acts]; exact begun) here', execRow_graft run', operated_run got', List.append_assoc]
      rfl
  | false =>
    simp only [accRow, Bool.false_eq_true, ↓reduceIte] at ok ⊢
    obtain ⟨s₁, mid, h, run, rest⟩ := of_execRow_graft ok
    obtain ⟨t₁, more, eq, al₁, run', value⟩ := both run
    obtain ⟨begun, o, held, rest⟩ := of_read at_ rest
    rw [kept_left al al₁ cell, here] at held
    cases held
    obtain ⟨d, v, rfl, got, rest⟩ := operated_ok rest
    refine ⟨d, v, s₁, t₁, more ++ [.access { kind := .read, place := .binding act x } none], al₁, begun, got, ?_, value,
      ?_⟩
    · rw [eq, List.append_assoc] at rest
      exact rest
    · intro u' v' here' got'
      have now : t₁.root? (.binding act x) = some (.owned u') := (kept_right al al₁ cell).trans here'
      rw [execRow_graft run', run_read at_ (by rw [al₁.acts]; exact begun) now, operated_run got', List.append_assoc]

/-- The roots that differ once an accumulating row has kept its old value at
`O`. -/
def withOld (V : Root → Bool) (O : Root) : Root → Bool := fun r => V r || r == O

/-- A row that accumulates a cell by an operation, from two stores that differ at
the cells alone. -/
theorem accRow_alike {hold : Held → Held} {O : Place} {C : Control Q} {y : String} {own : ActId}
    (owned : ∀ v, hold (.owned v) = .owned v) (al : Alike V ks ls s t)
    (at_ : T.redirectBy r.redirect = .binding act x) (old : O.redirectBy r.redirect = .binding own y)
    (cell : V (.binding act x) = true) (apart : V (.binding own y) = false)
    (here : s.root? (.binding act x) = some (.owned u))
    (quiet : ∀ s' evs ctl, execRow r E s [] = .ok s' evs ctl → ∀ a ∈ RowEvent.accesses evs, V a.place.root = false)
    (ok : execRow r (accRow left eval T E (displace hold T O C)) s acc = .ok s' evs ctl) :
    ∃ d v, (∃ s₂ mid, execRow r E s [] = .ok s₂ mid (.goto (.owned d))) ∧ eval (pairOf left u d) = .ok v ∧ ctl = C ∧
      s'.root? (.binding act x) = some (.owned v) ∧
      s'.root? (.binding own y) = some (.owned u) ∧
      (∀ q, V q = true → q ≠ .binding act x → s'.root? q = s.root? q) ∧
      ∀ u' v' : Owned, t.root? (.binding act x) = some (.owned u') → eval (pairOf left u' d) = .ok v' →
        ∃ t', execRow r (accRow left eval T E (displace hold T O C)) t acc = .ok t' evs C ∧
          s'.without (withOld V (.binding own y)) = t'.without (withOld V (.binding own y)) ∧ order t' = order s' ∧
          t'.root? (.binding act x) = some (.owned v') ∧ t'.root? (.binding own y) = some (.owned u') ∧
          ∀ q, V q = true → q ≠ .binding act x → t'.root? q = t.root? q := by
  have ne : (Root.binding own y) ≠ .binding act x := by
    intro e
    rw [e, cell] at apart
    cases apart
  obtain ⟨d, v, s₁, t₁, more, al₁, begun, got, rest, value, goes⟩ := of_accRow al at_ cell here quiet ok
  have here₁ : s₁.root? (.binding act x) = some (.owned u) := (kept_left al al₁ cell).trans here
  have begunOld : s₁.acts.contains own = true := by
    unfold displace at rest
    rw [run_read at_ begun here₁] at rest
    exact of_write old rest
  -- The last three accesses from a store that holds `w` at the cell.
  have ends : ∀ {s₂ : Store} {w z : Owned} {before : List RowEvent}, s₂.acts = s₁.acts →
      s₂.root? (.binding act x) = some (.owned w) →
      execRow r (displace hold T O C (.owned z)) s₂ before =
        .ok ((s₂.setRoot (.binding own y) (some (.owned w))).setRoot (.binding act x) (some (.owned z)))
          (before ++ [.access { kind := .read, place := .binding act x } none] ++
            [.access { kind := .write, place := .binding own y } none] ++
            [.access { kind := .write, place := .binding act x } none]) C := by
    intro s₂ w z before acts held
    unfold displace
    rw [run_read at_ (by rw [acts]; exact begun) held, owned, run_write old (by rw [acts]; exact begunOld),
      run_write at_ (by rw [setRoot_acts, acts]; exact begun)]
    rfl
  have others : ∀ {s₂ : Store} {w z : Owned} (q : Root), V q = true → q ≠ .binding act x →
      ((s₂.setRoot (.binding own y) (some (.owned w))).setRoot (.binding act x) (some (.owned z))).root? q =
        s₂.root? q := by
    intro s₂ w z q hq other
    rw [Store.root?_setRoot_other _ _ other, Store.root?_setRoot_other]
    intro e
    rw [e, apart] at hq
    cases hq
  rw [ends rfl here₁] at rest
  simp only [RowResult.ok.injEq] at rest
  obtain ⟨rfl, rfl, rfl⟩ := rest
  refine ⟨d, v, value, got, rfl, Store.root?_setRoot_self _ _ _, ?_, ?_, ?_⟩
  · rw [Store.root?_setRoot_other _ _ ne, Store.root?_setRoot_self]
  · intro q hq other
    rw [others q hq other]
    exact kept_left al al₁ hq
  · intro u' v' here' got'
    have now : t₁.root? (.binding act x) = some (.owned u') := (kept_right al al₁ cell).trans here'
    refine ⟨_, (goes u' v' here' got').trans (ends al₁.acts now), ?_, ?_, Store.root?_setRoot_self _ _ _, ?_, ?_⟩
    · have inCell : withOld V (.binding own y) (.binding act x) = true := by simp [withOld, cell]
      have inOld : withOld V (.binding own y) (.binding own y) = true := by simp [withOld]
      rw [setRoot_varied _ inCell, setRoot_varied _ inOld, setRoot_varied _ inCell, setRoot_varied _ inOld]
      exact sameWider al₁.same fun q hq => by simp [withOld, hq]
    · simp only [order_setRoot, al₁.ordered, Option.isSome_some]
    · rw [Store.root?_setRoot_other _ _ ne, Store.root?_setRoot_self]
    · intro q hq other
      rw [others q hq other]
      exact kept_right al al₁ hq

/-- A row that marks a cell writes its one value from either store. -/
theorem markRow_alike {C : Control Q} {v : Owned} (al : Alike V ks ls s t)
    (at_ : T.redirectBy r.redirect = .binding act x) (cell : V (.binding act x) = true)
    (ok : execRow r (.write T (.owned v) (.finish C)) s acc = .ok s' evs ctl) :
    ctl = C ∧ s'.root? (.binding act x) = some (.owned v) ∧
      (∀ q, V q = true → q ≠ .binding act x → s'.root? q = s.root? q) ∧
      ∃ t', execRow r (.write T (.owned v) (.finish C)) t acc = .ok t' evs C ∧ s'.without V = t'.without V ∧
        order t' = order s' ∧ t'.root? (.binding act x) = some (.owned v) ∧
        ∀ q, V q = true → q ≠ .binding act x → t'.root? q = t.root? q := by
  have begun := of_write at_ ok
  rw [run_write at_ begun] at ok
  simp only [execRow, RowResult.ok.injEq] at ok
  obtain ⟨rfl, rfl, rfl⟩ := ok
  refine ⟨rfl, Store.root?_setRoot_self _ _ _, fun q _ other => Store.root?_setRoot_other _ _ other, _,
    run_write at_ (by rw [al.acts]; exact begun), ?_, by simp only [order_setRoot, al.ordered],
    Store.root?_setRoot_self _ _ _, fun q _ other => Store.root?_setRoot_other _ _ other⟩
  rw [setRoot_varied _ cell, setRoot_varied _ cell]
  exact al.same

end Alike

end Varied
end Kernel
