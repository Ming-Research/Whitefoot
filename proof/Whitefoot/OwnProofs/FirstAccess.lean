import Whitefoot.StopStatements
import Whitefoot.OwnProofs.DistinctReleases
import Whitefoot.OwnProofs.ExitHistory
import Whitefoot.OwnProofs.FormedFit
import Whitefoot.OwnProofs.RowReads
import Whitefoot.OwnProofs.TransferArguments

/-!
# No row is stuck at its first access (part L4)

The frame invariant gives the store at the start of a row, so it decides the
first access of any row, completed or not. The row attempts its node's first
access (`RowsAttemptTheirNode`), and that access is one of five (`First`,
`first_of_event`): a write of a whole binding; a read of the reference variable
a place goes through, which is valid; a read of the binding a subscript was
captured from or the reference a map's key is read through, in which the state
holds a value; an access of a place rooted at a live binding or a constant, or
of a descriptor word on its path; or a transfer's take of its first argument,
which the self-tail call before it left (`TransferArguments.prepared`). Each is defined in a store the frame agrees
with (`firstAccessesDefined`).
-/

namespace Kernel
namespace FirstAccess

/-! ## A place that is there can be emptied -/

theorem set_of_get : ∀ {ps : Parts} {i : Nat} {o : Option Owned}, ps.get? i = some o →
    ∀ w, ∃ qs, ps.set? i w = some qs ∧ qs ≠ .nil
  | .nil, _, _, h, _ => by simp [Parts.get?] at h
  | .vacant r, 0, _, _, w => by cases w <;> exact ⟨_, rfl, by simp⟩
  | .full v r, 0, _, _, w => by cases w <;> exact ⟨_, rfl, by simp⟩
  | .vacant r, i + 1, _, h, w => by
    obtain ⟨qs, eq, _⟩ := set_of_get (ps := r) (i := i) (by simpa [Parts.get?] using h) w
    exact ⟨.vacant qs, by simp [Parts.set?, eq], by simp⟩
  | .full v r, i + 1, _, h, w => by
    obtain ⟨qs, eq, _⟩ := set_of_get (ps := r) (i := i) (by simpa [Parts.get?] using h) w
    exact ⟨.full v qs, by simp [Parts.set?, eq], by simp⟩

/-- What an entry of a map becomes with a part of it changed is still an
entry. -/
theorem pack_part {ps : Option Parts} {c c' : Owned} {j : Nat} {rest : Path} {w : Option Owned}
    (entry : Sparse.unpack ps = some c) (set : c.setAt (j :: rest) w = some c') :
    ∃ qs, Sparse.pack (some c') = some qs := by
  have shape : ∀ {qs : Parts}, qs ≠ .nil → ∃ xs, Sparse.pack (some (.agg false 1 qs)) = some xs := by
    intro qs ne
    cases qs with
    | nil => exact absurd rfl ne
    | vacant r => exact ⟨_, rfl⟩
    | full v r => exact ⟨_, rfl⟩
  have changed : ∀ {tag : Nat} {ps qs : Parts} {w : Option Owned}, ps.set? j w = some qs →
      ps ≠ .nil → qs ≠ .nil := by
    intro _ ps qs w h ne e
    subst e
    cases ps with
    | nil => exact ne rfl
    | vacant r => cases j <;> cases w <;> simp [Parts.set?] at h
    | full v r => cases j <;> cases w <;> simp [Parts.set?] at h
  cases ps with
  | none =>
    obtain rfl := Option.some.inj entry
    cases rest <;> simp [Owned.setAt, Parts.set?, Parts.get?] at set
  | some ps =>
    cases ps with
    | nil => simp [Sparse.unpack] at entry
    | vacant r | full v r =>
      obtain rfl := Option.some.inj entry
      simp only [Owned.setAt] at set
      repeat' split at set
      all_goals first
        | (cases set; done)
        | (obtain ⟨qs, eq, rfl⟩ := Option.map_eq_some_iff.mp set
           exact shape (changed (tag := 0) eq (by simp)))

theorem empty_of_at : ∀ (path : Path) (v : Owned) {w : Owned}, path ≠ [] → v.at? path = some w →
    ∃ v', v.setAt path none = some v'
  | [], _, _, ne, _ => absurd rfl ne
  | i :: rest, v, w, _, h => by
    cases v with
    | agg hp tag ps =>
      simp only [Owned.at?] at h
      split at h
      · rename_i c hc
        cases rest with
        | nil =>
          obtain ⟨qs, eq, _⟩ := set_of_get hc none
          exact ⟨.agg hp tag qs, by simp [Owned.setAt, eq]⟩
        | cons j rest =>
          obtain ⟨c', set⟩ := empty_of_at (j :: rest) c (by simp) h
          obtain ⟨qs, eq, _⟩ := set_of_get hc (some c')
          exact ⟨.agg hp tag qs, by
            rw [Owned.setAt]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hc, set, eq, Option.map_some]⟩
      · cases h
    | keyed m =>
      simp only [Owned.at?] at h
      split at h
      · rename_i c hc
        cases rest with
        | nil => exact ⟨.keyed (m.put i (some .nil)), by
            simp only [Owned.setAt, List.isEmpty_nil, ↓reduceIte, Sparse.set?, Sparse.pack, Option.map_some]⟩
        | cons j rest =>
          obtain ⟨c', set⟩ := empty_of_at (j :: rest) c (by simp) h
          obtain ⟨qs, eq⟩ := pack_part hc set
          exact ⟨.keyed (m.put i qs), by
            rw [Owned.setAt]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hc, set, Sparse.set?, eq, Option.map_some]⟩
      · cases h
    | _ => simp [Owned.at?] at h

/-- A place that holds a value can be left with none. -/
theorem put_none {s : Store} {q : Place} (h : s.holds q = true) : ∃ t, s.put q none = some t := by
  obtain ⟨r, path⟩ := q
  cases path with
  | nil => exact ⟨_, rfl⟩
  | cons i rest =>
    unfold Store.holds Store.get? at h
    simp only at h
    cases hr : s.root? r with
    | none => simp [hr] at h
    | some x =>
      cases x with
      | owned v =>
        cases hv : v.at? (i :: rest) with
        | none => simp [hr, hv] at h
        | some w =>
          obtain ⟨v', set⟩ := empty_of_at (i :: rest) v (by simp) hv
          exact ⟨s.setRoot r (some (.owned v')), by simp only [Store.put, hr, set, Option.map_some]⟩
      | ref _ => simp [hr] at h
      | range _ _ => simp [hr] at h

/-! ## The first access of a node -/

section Static
variable {Ty : Type} [DecidableEq Ty] {kw : KeyWidths} {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {sa : SAccess Ty}

/-- What the first access of a node is, in the state `a` it is judged at. -/
inductive First (c : Ctx Ty) (a : AState Ty) : SAccess Ty → Prop
  /-- A write of a whole binding. -/
  | write (x : String) : First c a ⟨.write, [bindingLoc x], false, none, none⟩
  /-- An assignment of a dead binding. -/
  | whole (x : String) (locs : List (Loc Ty)) : First c a ⟨.write, locs, false, some (wholeOf x), none⟩
  /-- A read of the valid reference variable a place goes through, or a map's
  key is read through. -/
  | held {x : String} {key : Option KeyRead} (h : FirstEvent.Valid a.holders x) :
      First c a ⟨.read, [bindingLoc x], false, none, key⟩
  /-- A read of the live binding a captured subscript is of. -/
  | live {x : String} {key : Option KeyRead} (h : x ∈ a.live) : First c a ⟨.read, [bindingLoc x], false, none, key⟩
  /-- An access of a place that goes through no reference variable. -/
  | at_ {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool} {p : RPlace Ty} (nw : kind ≠ .write)
      (through : holderOf c p = none) (parts : namesPart p = false)
      (owner : .deref ∉ p.steps → ∀ x, ownRoot c p = some x → x ∈ a.live)
      (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x ∧ kind = .read) :
      First c a ⟨kind, locs, mark, some p, none⟩

/-- What the first access of a place's resolution needs of the place. -/
structure Fit (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop where
  ready : placeReady c a p
  parts : namesPart p = false
  typed : stepsTyped c.tc c.body p = true
  root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x
  syms : ∀ s ∈ p.steps, ∀ i ∈ s.syms, ∀ x, c.body.syms.find? (·.1 == i) = some x → a.readable x.2 = true

theorem head_append {α : Type} {xs ys : List α} {x : α} (h : (xs ++ ys).head? = some x) :
    xs.head? = some x ∨ xs = [] ∧ ys.head? = some x := by
  cases xs with
  | nil => exact .inr ⟨rfl, h⟩
  | cons y xs => exact .inl h

theorem head_flatMap {α β : Type} {g : α → List β} {y : β} : ∀ {xs : List α},
    (xs.flatMap g).head? = some y → ∃ x ∈ xs, (g x).head? = some y
  | [], h => by simp at h
  | x :: xs, h => by
    rw [List.flatMap_cons] at h
    rcases head_append h with h | ⟨_, h⟩
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨z, mem, hz⟩ := head_flatMap h
      exact ⟨z, List.mem_cons_of_mem _ mem, hz⟩

omit [DecidableEq Ty] in
/-- A place cut from one that goes through no reference variable, with a word
step after it, goes through none. -/
theorem word_holder (h : holderOf c p = none) (n w : Nat) :
    holderOf c ((p.take n).extend [.measure w]) = none := by
  rcases p with ⟨r, steps⟩
  cases r <;> cases steps <;> cases n <;> first
    | rfl
    | (rename_i s rest n; cases s <;> first | rfl | exact h)

/-- The word at a base cut from a place is read at a place rooted as it is. -/
theorem word_first (through : holderOf c p = none) (parts : namesPart p = false)
    (owner : ∀ x, ownRoot c p = some x → x ∈ a.live) (plain : .deref ∉ p.steps)
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x) (ls : List (Loc Ty)) (n w : Nat) :
    First c a (wordRead ls (p.take n) w) := by
  refine .at_ (by simp) (word_holder through n w) ?_ ?_ (root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩)
  · unfold namesPart at parts ⊢
    simp only [List.any_eq_false] at parts ⊢
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact parts s (List.mem_of_mem_take hs)
    · rw [List.mem_singleton.mp hs]
      simp
  · intro _ x hx
    apply owner x
    have none_ : p.steps.contains .deref = false := by simpa using plain
    unfold ownRoot at hx ⊢
    change (match p.root with
      | .binding y =>
        if c.body.isOwn y && !((p.take n).extend [.measure w]).steps.contains .deref then some y else none
      | _ => none) = some x at hx
    cases hr : p.root with
    | binding y =>
      simp only [hr] at hx ⊢
      split at hx
      · rename_i own
        rw [ite_eq_left (by rw [none_]; simpa using (Bool.and_eq_true_iff.mp own).1)]
        exact hx
      · cases hx
    | _ => simp [hr] at hx

/-- A read of a binding the state holds a value in. -/
theorem readable_first {x : String} {key : Option KeyRead} (h : a.readable x = true) :
    First c a ⟨.read, [bindingLoc x], false, none, key⟩ := by
  rcases Bool.or_eq_true_iff.mp h with live | valid
  · exact .live (List.contains_iff_mem.mp live)
  · obtain ⟨g, found, ok⟩ := any_witness valid
    exact .held ⟨g, found, Option.isNone_iff_eq_none.mp ok⟩

theorem sym_first {i : Sym} (live : ∀ x, c.body.syms.find? (·.1 == i) = some x → a.readable x.2 = true)
    (h : sa ∈ symRead (Ty := Ty) c.body i) : First c a sa := by
  unfold symRead at h
  split at h
  · rename_i y x found
    rw [List.mem_singleton.mp h]
    exact readable_first (live _ found)
  · cases h

/-- A slot path has a referent step only at its start, through a reference
variable. -/
theorem no_deref (typed : stepsTyped c.tc c.body p = true) (slot : ∃ s ∈ p.steps, s.isSlot = true)
    (through : holderOf c p = none) : .deref ∉ p.steps := by
  intro mem
  obtain ⟨_, steps⟩ := slot_path_typed typed (List.any_eq_true.mpr slot)
  obtain ⟨n, lt, at_⟩ := List.getElem_of_mem mem
  have here := steps n lt
  have get : p.steps[n]? = some .deref := by rw [List.getElem?_eq_getElem lt, at_]
  unfold slotStepTyped at here
  simp only [get] at here
  split at here
  · rename_i t s _ hs
    obtain rfl := Option.some.inj hs
    simp only [Bool.and_eq_true, beq_iff_eq] at here
    obtain ⟨rfl, ref⟩ := here
    rcases p with ⟨r, l⟩
    cases l with
    | nil => cases get
    | cons s rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at get
      subst get
      cases r <;> simp at ref
      simp [holderOf, ref] at through
  · cases here

/-- The first access of a place's resolution. -/
theorem resolve_first (fit : Fit c a p) (h : (resolveAccesses kw c a p).head? = some sa) : First c a sa := by
  unfold resolveAccesses at h
  cases through : holderOf c p with
  | some r =>
    simp only [through, List.cons_append, List.head?_cons, Option.some.injEq] at h
    subst h
    exact .held (fit.ready.1 r through)
  | none =>
    have written : writtenSteps c p = (0, p.steps) := by simp [writtenSteps, through]
    have quiet : ∀ x, p.root ≠ .state x := by
      intro x hx
      rcases fit.root with ⟨y, hy⟩ | ⟨y, hy⟩ <;> rw [hy] at hx <;> cases hx
    simp only [through, written] at h
    rcases head_append h with h | ⟨_, h⟩
    · cases h
    · obtain ⟨n, _, here⟩ := head_flatMap h
      simp only [Nat.zero_add] at here
      have inside := List.mem_of_mem_head? (Option.mem_def.mpr here)
      cases hs : p.steps[n]? with
      | none => simp [hs] at inside
      | some s =>
        have ms : s ∈ p.steps := List.mem_of_getElem? hs
        have sym : ∀ i ∈ s.syms, sa ∈ symRead (Ty := Ty) c.body i → First c a sa :=
          fun i hi hsa => sym_first (fit.syms s ms i hi) hsa
        have word : s.isSlot = true → ∀ ls w, First c a (wordRead ls (p.take n) w) := by
          intro slot ls w
          exact word_first through fit.parts
            (fun x hx => fit.ready.2 x hx (by intro e; rw [e] at ms; cases ms))
            (no_deref fit.typed ⟨s, ms, slot⟩ through) fit.root ls n w
        have words : s.isSlot = true → ∀ (q : Prop) [Decidable q] (ls : List (Loc Ty)) (u v : Nat),
            sa ∈ (if q then [wordRead ls (p.take n) u, wordRead ls (p.take n) v] else []) → First c a sa := by
          intro slot q _ ls u v hsa
          split at hsa
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsa
            rcases hsa with rfl | rfl <;> exact word slot _ _
          · cases hsa
        cases s with
        | index t i =>
          simp only [hs, List.mem_append] at inside
          rcases inside with h | h
          · exact sym i (by simp [StepR.syms]) h
          · exact words rfl _ _ _ _ h
        | range t lo hi =>
          simp only [hs, List.mem_append] at inside
          rcases inside with (h | h) | h
          · exact sym lo (by simp [StepR.syms]) h
          · exact sym hi (by simp [StepR.syms]) h
          · exact words rfl _ _ _ _ h
        | page t i =>
          simp only [hs, List.mem_append, List.mem_singleton] at inside
          rcases inside with (h | rfl) | h
          · exact sym i (by simp [StepR.syms]) h
          · exact word rfl _ _
          · exact words rfl _ _ _ _ h
        | segment t i =>
          simp only [hs] at inside
          exact sym i (by simp [StepR.syms]) inside
        | key i =>
          simp only [hs, keyAccesses, Body.keyVar?] at here
          cases found : c.body.syms.find? (·.1 == i) with
          | none => simp [found] at here
          | some x =>
            simp only [found, Option.map_some, List.head?_cons, Option.some.injEq] at here
            subst here
            exact readable_first (fit.syms _ ms i (by simp [StepR.syms]) x found)
        | part t w =>
          simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at inside
          rcases inside with rfl | rfl | rfl <;> exact word rfl _ _
        | _ => simp [hs] at inside

omit [DecidableEq Ty] in
/-- A place whose resolution makes no access goes through no reference
variable. -/
theorem through_none (h : resolveAccesses kw c a p = []) : holderOf c p = none := by
  cases through : holderOf c p with
  | none => rfl
  | some r => simp [resolveAccesses, through] at h

/-- The first access of a place's resolution and of an access at the place
after it. -/
theorem place_first (fit : Fit c a p) (owner : ∀ x, ownRoot c p = some x → x ∈ a.live)
    {kind : AccessKind} {mark : Bool} {locs : List (Loc Ty)} {rest : List (SAccess Ty)} (nw : kind ≠ .write)
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x ∧ kind = .read)
    (h : (resolveAccesses kw c a p ++ ⟨kind, locs, mark, some p, none⟩ :: rest).head? = some sa) : First c a sa := by
  rcases head_append h with h | ⟨none_, h⟩
  · exact resolve_first fit h
  · obtain rfl := Option.some.inj h
    exact .at_ nw (through_none none_) fit.parts (fun _ => owner) root

/-! ### The operands of an event -/

/-- What an operand judged in the state `a` gives. -/
def Used (c : Ctx Ty) (a : AState Ty) : Leaf Ty → Prop
  | .lit _ => True
  | .use p sp => FirstEvent.Ready c a p ∧ namesPart p = false ∧ (sp = .move → consumeRejection c p = none)

def UsedArg (c : Ctx Ty) (a : AState Ty) : Arg Ty → Prop
  | .own l => Used c a l
  | .ref p => FirstEvent.Ready c a p ∧ namesPart p = false

theorem no_part (h : accessRejection c a p = none) : namesPart p = false := by
  cases hn : namesPart p with
  | false => rfl
  | true => simp [accessRejection, placeRejection, hn] at h

theorem Used.back {s : AState Ty} (r : FirstEvent.Restricts a s) {l : Leaf Ty} (h : Used c s l) : Used c a l := by
  cases l with
  | lit => trivial
  | use p sp => exact ⟨r.back h.1, h.2⟩

theorem UsedArg.back {s : AState Ty} (r : FirstEvent.Restricts a s) {x : Arg Ty} (h : UsedArg c s x) :
    UsedArg c a x := by
  cases x with
  | own l => exact Used.back r h
  | ref p => exact ⟨r.back h.1, h.2⟩

omit [DecidableEq Ty] in
/-- A fold that rejects nothing judged each operand in a state no wider than
its first. -/
theorem operands {α : Type} (G : AState Ty → α → Prop)
    (back : ∀ {a s x}, FirstEvent.Restricts a s → G s x → G a x) (step : FirstEvent.Acc Ty → α → FirstEvent.Acc Ty)
    (one : ∀ z x, FirstEvent.Restricts z.1 (step z x).1 ∧ ((step z x).2 = [] → z.2 = [] ∧ G z.1 x)) :
    ∀ (xs : List α) (z : FirstEvent.Acc Ty), (xs.foldl step z).2 = [] → z.2 = [] ∧ ∀ x ∈ xs, G z.1 x
  | [], z, h => ⟨h, by simp⟩
  | x :: xs, z, h => by
    obtain ⟨narrow, ok⟩ := one z x
    obtain ⟨here, rest⟩ := operands G back step one xs (step z x) h
    obtain ⟨clean, first⟩ := ok here
    refine ⟨clean, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact first
    · exact back narrow (rest y hy)

theorem leaf_used (z : FirstEvent.Acc Ty) (l : Leaf Ty) : FirstEvent.Restricts z.1 (FirstEvent.leafStep c z l).1 ∧
    ((FirstEvent.leafStep c z l).2 = [] → z.2 = [] ∧ Used c z.1 l) := by
  refine ⟨(FirstEvent.leaf c z l).1, fun h => ?_⟩
  obtain ⟨clean, ready⟩ := (FirstEvent.leaf c z l).2 h
  refine ⟨clean, ?_⟩
  cases l with
  | lit => trivial
  | use p sp =>
    have judged : (useLeaf c z.1 (.use p sp)).2 = [] := (List.append_eq_nil_iff.mp h).2
    cases ha : accessRejection c z.1 p with
    | some r => simp [useLeaf, ha] at judged
    | none =>
      refine ⟨ready p rfl, no_part ha, ?_⟩
      rintro rfl
      cases hc : consumeRejection c p with
      | none => rfl
      | some r => simp [useLeaf, ha, hc] at judged

theorem leaves_used {ls : List (Leaf Ty)} (h : (useLeaves c a ls).2 = []) : ∀ l ∈ ls, Used c a l :=
  (operands (Used c) (fun r => Used.back r) (FirstEvent.leafStep c) leaf_used ls (a, []) h).2

theorem args_used {args : List (Arg Ty)} {ws : List (RPlace Ty)} {d : Option String}
    (h : (callStep c a args ws d).2 = []) : ∀ x ∈ args, UsedArg c a x := by
  refine (operands (UsedArg c) (fun r => UsedArg.back r) (FirstEvent.argStep c) ?_ args (a, []) ?_).2
  · intro z x
    cases x with
    | own l => exact leaf_used z l
    | ref p =>
      refine ⟨(FirstEvent.argument c z (.ref p)).1, fun h => ?_⟩
      obtain ⟨clean, ready⟩ := (FirstEvent.argument c z (.ref p)).2 h
      have none_ : formationRejection c z.1 p = none := by
        simpa using (List.append_eq_nil_iff.mp h).2
      exact ⟨clean, ready p rfl, (RowPrefixReferencesProof.formation_checks none_).1⟩
  · unfold callStep at h
    cases d <;> exact (List.append_eq_nil_iff.mp h).1

/-- What a program's form gives of each place an event names
(`programPlacesNamed`, `callsTyped`). -/
structure Named (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop where
  typed : stepsTyped c.tc c.body p = true
  root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x
  syms : ∀ s ∈ p.steps, ∀ i ∈ s.syms, ∀ x, c.body.syms.find? (·.1 == i) = some x → a.readable x.2 = true

theorem Named.fit (n : Named c a p) (ready : placeReady c a p) (parts : namesPart p = false) : Fit c a p :=
  ⟨ready, parts, n.typed, n.root, n.syms⟩

theorem leaf_first {l : Leaf Ty} (used : Used c a l) (named : ∀ p sp, l = .use p sp → Named c a p)
    (h : (leafAccesses kw c a l).head? = some sa) : First c a sa := by
  cases l with
  | lit => cases h
  | use p sp =>
    obtain ⟨ready, parts, consumes⟩ := used
    have n := named p sp rfl
    have fit := n.fit ready.place parts
    cases sp with
    | bare => exact place_first fit ready.2 (by simp) (n.root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩) h
    | move =>
      refine place_first fit ready.2 (by simp) (.inl ?_) h
      rcases n.root with root | ⟨x, hx⟩
      · exact root
      · have := consumes rfl
        simp [consumeRejection, ownRoot, hx] at this

theorem leaves_first {ls : List (Leaf Ty)} (used : ∀ l ∈ ls, Used c a l)
    (named : ∀ p sp, .use p sp ∈ ls → Named c a p) (h : (ls.flatMap (leafAccesses kw c a)).head? = some sa) :
    First c a sa := by
  obtain ⟨l, mem, h⟩ := head_flatMap h
  exact leaf_first (used l mem) (fun p sp e => named p sp (e ▸ mem)) h

omit [DecidableEq Ty] in
theorem leaf_quiet {l : Leaf Ty} (h : leafAccesses kw c a l = []) : ∃ v, l = .lit v := by
  cases l with
  | lit v => exact ⟨v, rfl⟩
  | use p sp => cases sp <;> simp [leafAccesses] at h

/-- Operands that make no access are literals, whose use changes nothing. -/
theorem leaves_quiet : ∀ {ls : List (Leaf Ty)} (z : FirstEvent.Acc Ty), ls.flatMap (leafAccesses kw c a) = [] →
    (ls.foldl (FirstEvent.leafStep c) z).1 = z.1
  | [], _, _ => rfl
  | l :: ls, z, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨one, rest⟩ := List.append_eq_nil_iff.mp h
    obtain ⟨v, rfl⟩ := leaf_quiet one
    exact leaves_quiet (FirstEvent.leafStep c z (.lit v)) rest

theorem writes_first {α : Type} {g : α → String} {xs : List α}
    (h : sa ∈ xs.map fun x => (⟨.write, [bindingLoc (g x)], false, none, none⟩ : SAccess Ty)) : First c a sa := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
  exact .write _

/-! ### The first access of an event -/

/-- The first access of an accepted event that is no transfer. -/
theorem first_of_event {prog : OwnProgram Ty} {fn k : Nat} {e : Ev Ty} (move : e.isTransfer = false)
    (clean : (evStep c a e).2 = []) (typed : evTyped c.tc prog fn c.body e = true)
    (named : ∀ p ∈ e.places, Named c a p)
    (target : ∀ p f args ws, e = .update p f args ws → ∀ x, p.root ≠ .constant x)
    (syms : ∀ i ∈ e.captures, ∀ x, c.body.syms.find? (·.1 == i) = some x → a.readable x.2 = true)
    (h : (evAccesses kw c a k e).head? = some sa) : First c a sa := by
  have access : ∀ {p : RPlace Ty} {locs : List (Loc Ty)} {rest : List (SAccess Ty)}, p ∈ e.places →
      accessRejection c a p = none → (resolveAccesses kw c a p ++ ⟨.read, locs, false, some p, none⟩ :: rest).head? = some sa →
      First c a sa := by
    intro p locs rest mem ok h
    have ready := FirstEvent.access ok
    exact place_first ((named p mem).fit ready.place (no_part ok)) ready.2 (by simp)
      ((named p mem).root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩) h
  have formed : ∀ {p : RPlace Ty}, p ∈ e.places → formationRejection c a p = none →
      (resolveAccesses kw c a p).head? = some sa → First c a sa := by
    intro p mem ok h
    exact resolve_first ((named p mem).fit (FirstEvent.formation ok).place
      (RowPrefixReferencesProof.formation_checks ok).1) h
  have source : ∀ {ls : List (Leaf Ty)}, (∀ p sp, .use p sp ∈ ls → p ∈ e.places) → (useLeaves c a ls).2 = [] →
      (ls.flatMap (leafAccesses kw c a)).head? = some sa → First c a sa :=
    fun inside ok h => leaves_first (leaves_used ok) (fun p sp mem => named p (inside p sp mem)) h
  have inSource : ∀ {s : Src Ty} {p : RPlace Ty} {sp : Spell}, .use p sp ∈ s.leaves → p ∈ s.places :=
    fun mem => List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  have single : ∀ {x : String}, ([⟨.write, [bindingLoc x], false, none, none⟩] : List (SAccess Ty)).head? = some sa →
      First c a sa := by
    intro x h
    obtain rfl := Option.some.inj h
    exact .write x
  cases e with
  | init x s =>
    rcases head_append h with h | ⟨_, h⟩
    · exact source (fun p sp mem => inSource mem) clean h
    · exact single h
  | assign p s =>
    obtain ⟨ok, ready⟩ := FirstEvent.assigned clean
    have parts : namesPart p = false := by
      simp only [evTyped, Bool.and_eq_true, Bool.not_eq_true'] at typed
      exact typed.1
    have n := named p List.mem_cons_self
    simp only [evAccesses, List.append_assoc] at h
    rcases head_append h with h | ⟨none_, h⟩
    · exact source (fun q sp mem => List.mem_cons_of_mem _ (inSource mem)) ok h
    have same : (useLeaves c a s.leaves).1 = a := leaves_quiet (a, []) none_
    rw [same] at h
    rcases head_append h with h | ⟨quiet, h⟩
    · exact resolve_first (n.fit ready parts) h
    have through := through_none quiet
    cases judged : targetJudgment c a p with
    | displaces =>
      simp only [judged, List.cons_append, List.head?_cons, Option.some.injEq] at h
      subst h
      refine .at_ (by simp) through parts (fun _ x hx => ?_) (n.root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩)
      exact RowOwners.displaces_live judged hx
    | reinit x =>
      simp only [judged, List.nil_append, List.head?_cons, Option.some.injEq] at h
      subst h
      have eq : p = wholeOf x := by
        have whole := ExitPlaces.reinit_whole judged
        rcases p with ⟨r, steps⟩
        cases r <;> cases steps <;> simp [RPlace.wholeBinding] at whole
        rw [whole]
        rfl
      rw [eq]
      exact .whole x _
    | rejected r =>
      simp only [evStep, same, judged] at clean
      split at clean <;> simp at clean
  | update p f args ws =>
    have ok : accessRejection c a p = none := by
      simp only [evStep] at clean
      split at clean
      · simp at clean
      · assumption
    have n := named p (by simp [Ev.places])
    have ready := FirstEvent.access ok
    simp only [evAccesses, List.append_assoc, List.singleton_append] at h
    refine place_first (n.fit ready.place (no_part ok)) ready.2 (by split <;> simp) (.inl ?_) h
    rcases n.root with root | ⟨x, hx⟩
    · exact root
    · exact absurd hx (target p f args ws rfl x)
  | swap p q =>
    simp only [evStep] at clean
    split at clean
    · simp at clean
    · simp at clean
    · rename_i hp hq
      have okp := swapOperandAccess hp
      have okq := swapOperandAccess hq
      have np := named p (by simp [Ev.places])
      have nq := named q (by simp [Ev.places])
      have rp := FirstEvent.access okp
      simp only [evAccesses, List.append_assoc] at h
      rcases head_append h with h | ⟨quiet, h⟩
      · exact resolve_first (np.fit rp.place (no_part okp)) h
      rcases head_append h with h | ⟨_, h⟩
      · exact resolve_first (nq.fit (FirstEvent.access okq).place (no_part okq)) h
      obtain rfl := Option.some.inj h
      exact .at_ (by simp) (through_none quiet) (no_part okp) (fun _ => rp.2)
        (np.root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩)
  | read p | test p _ | branch p | handle _ p =>
    exact access (by simp [Ev.places]) (by simpa [evStep] using clean) h
  | atomicBegin x p g =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    exact access (by simp [Ev.places]) (by simpa using clean.1) h
  | formRef r p =>
    have ok : formationRejection c a p = none := by
      simp only [evStep, formRef] at clean
      split at clean
      · simp at clean
      · assumption
    rcases head_append h with h | ⟨_, h⟩
    · exact formed (by simp [Ev.places]) ok h
    · exact single h
  | formEntries r m keys i =>
    simp only [evStep] at clean
    split at clean
    · rename_i okm okk
      simp only [evAccesses, List.append_assoc] at h
      rcases head_append h with h | ⟨_, h⟩
      · exact formed (by simp [Ev.places]) okm h
      have ready := FirstEvent.formation okk
      have n := named keys (by simp [Ev.places])
      exact place_first (n.fit ready.place (RowPrefixReferencesProof.formation_checks okk).1) ready.2 (by simp)
        (n.root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩) h
    · simp at clean
    · simp at clean
  | formRange r b lo hi =>
    simp only [evAccesses] at h
    cases ht : c.body.placeTy c.tc b with
    | none => simp [ht] at h
    | some t =>
      simp only [ht] at h
      rcases head_append h with h | ⟨_, h⟩
      · have ok : formationRejection c a (b.extend [.range t lo hi]) = none := by
          simp only [evStep, formRange, ht, formRef] at clean
          split at clean
          · simp at clean
          · assumption
        have n := named b (by simp [Ev.places])
        have shape : stepsTyped c.tc c.body (b.extend [.range t lo hi]) = true := by
          simp only [evTyped, ht] at typed
          split at typed
          · rename_i t' tb _ eq
            obtain rfl := Option.some.inj eq
            exact (Bool.and_eq_true_iff.mp typed).1
          · cases typed
        refine resolve_first ⟨(FirstEvent.formation ok).place, (RowPrefixReferencesProof.formation_checks ok).1, shape,
          n.root, ?_⟩ h
        intro s hs i hi'
        rcases List.mem_append.mp hs with hs | hs
        · exact n.syms s hs i hi'
        · rw [List.mem_singleton.mp hs] at hi'
          exact syms i (List.mem_append_right _ hi')
      · exact single h
  | selectRef p v bs =>
    have ok : accessRejection c a p = none := by
      simp only [evStep] at clean
      split at clean
      · simp at clean
      · assumption
    have ready := FirstEvent.access ok
    rcases head_append h with h | ⟨_, h⟩
    · exact resolve_first ((named p (by simp [Ev.places])).fit ready.place (no_part ok)) h
    · exact writes_first (List.mem_of_mem_head? (Option.mem_def.mpr h))
  | select l v bs cov =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    have used : Used c a l := (leaf_used (a, []) l).2 (by simpa [FirstEvent.leafStep] using clean.1) |>.2
    simp only [evAccesses, List.append_assoc] at h
    rcases head_append h with h | ⟨_, h⟩
    · exact leaf_first used (fun p sp e => named p (by subst e; simp [Ev.places])) h
    · rcases head_append h with h | ⟨_, h⟩
      · exact writes_first (List.mem_of_mem_head? (Option.mem_def.mpr h))
      · split at h
        · exact writes_first (g := coverName k) (List.mem_of_mem_head? (by simpa using h))
        · cases h
  | destructure l bs cov =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    have used : Used c a l := (leaf_used (a, []) l).2 (by simpa [FirstEvent.leafStep] using clean.1) |>.2
    simp only [evAccesses, List.append_assoc] at h
    rcases head_append h with h | ⟨_, h⟩
    · exact leaf_first used (fun p sp e => named p (by subst e; simp [Ev.places])) h
    · rcases head_append h with h | ⟨_, h⟩
      · exact writes_first (List.mem_of_mem_head? (Option.mem_def.mpr h))
      · split at h
        · exact writes_first (g := coverName k) (List.mem_of_mem_head? (by simpa using h))
        · cases h
  | call f args ws d tail =>
    have used := args_used clean
    rcases head_append h with h | ⟨_, h⟩
    · obtain ⟨x, mem, h⟩ := head_flatMap h
      cases x with
      | own l =>
        refine leaf_first (used _ mem) (fun p sp e => named p ?_) h
        subst e
        exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)
      | ref p =>
        obtain ⟨ready, parts⟩ := used _ mem
        exact resolve_first ((named p (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, mem, rfl⟩))).fit
          ready.place parts) h
    · split at h
      · exact writes_first (g := tempName "arg") (List.mem_of_mem_head? (by simpa using h))
      · cases h
  | ret s r =>
    cases s with
    | none => simp [evAccesses] at h
    | some s =>
      refine source (ls := s.leaves) (fun p sp mem => ?_) ?_ (by simpa [evAccesses] using h)
      · simp only [Ev.places, Option.map_some, Option.getD_some, List.mem_append]
        exact .inl (inSource mem)
      · cases r with
        | none => exact clean
        | some r => simp [evStep] at clean
  | pop b x =>
    have ok : accessRejection c a b = none := by
      simp only [evStep, popStep] at clean
      split at clean
      · simp at clean
      · assumption
    have n := named b (by simp [Ev.places])
    have ready := FirstEvent.access ok
    simp only [evAccesses, wordRead] at h
    have word : .deref ∉ ([.measure Layout.len] : List (StepR Ty)) := by simp
    rcases head_append h with h | ⟨quiet, h⟩
    · exact resolve_first (n.fit ready.place (no_part ok)) h
    obtain rfl := Option.some.inj h
    refine .at_ (by simp) (by rw [FirstEvent.holder_extend _ _ _ word]; exact through_none quiet) ?_
      (fun _ x hx => ready.2 x (by rwa [FirstEvent.owner_extend _ _ _ word] at hx))
      (n.root.imp_right fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩)
    have parts := no_part ok
    unfold namesPart at parts ⊢
    simp only [RPlace.extend, List.any_append, parts, List.any_cons, List.any_nil, Bool.or_false]
  | share x s t =>
    exact source (fun p sp mem => inSource mem) clean h
  | start f args x =>
    exact source (fun p sp mem => List.mem_filterMap.mpr ⟨_, mem, rfl⟩) clean h
  | transfer => cases move
  | storeRef | scopeExit | join | joinOne | atomicEnd => cases h

/-! ### The first access of a node -/

/-- An event that makes no access and has events after it, none of them an
exit's, changes no part of the state. -/
theorem quiet_step {k : Nat} {e : Ev Ty} (h : evAccesses kw c a k e = []) (goes : e.endsStep = false)
    (tail : e.isTailCall = false) : (evStep c a e).1 = a := by
  cases e with
  | formRange r b lo hi =>
    simp only [evAccesses] at h
    cases ht : c.body.placeTy c.tc b with
    | none => simp [evStep, formRange, ht]
    | some t => simp [ht] at h
  | selectRef p v bs =>
    simp only [evAccesses, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
    obtain ⟨_, rfl⟩ := h
    simp only [evStep]
    split <;> rfl
  | select l v bs cov =>
    simp only [evAccesses, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
    obtain ⟨⟨quiet, rfl⟩, _⟩ := h
    obtain ⟨w, rfl⟩ := leaf_quiet quiet
    rfl
  | destructure l bs cov =>
    simp only [evAccesses, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
    obtain ⟨⟨quiet, rfl⟩, _⟩ := h
    obtain ⟨w, rfl⟩ := leaf_quiet quiet
    rfl
  | storeRef => rfl
  | call f args ws d again => cases again <;> simp [Ev.endsStep, Ev.isTailCall] at goes tail
  | init | assign | swap | read | formRef | formEntries | pop => simp [evAccesses] at h
  | _ => simp [Ev.endsStep] at goes

omit [DecidableEq Ty] in
theorem ends_rest {e : Ev Ty} {es : List (Ev Ty)} (h : tailCallEnds (e :: es) = true) (no : e.isTailCall = false) :
    tailCallEnds es = true := (RowTail.tailCallEnds_cons no es).symm.trans h

theorem exits_quiet : ∀ (es : List (Ev Ty)) (a : AState Ty) (k : Nat), (∀ e ∈ es, e.isScopeExit = true) →
    nodeAccessesFrom kw c k a es = []
  | [], _, _, _ => rfl
  | e :: es, a, k, h => by
    have one := h e List.mem_cons_self
    cases e <;> try contradiction
    rw [nodeAccessesFrom, exits_quiet es _ _ fun e he => h e (List.mem_cons_of_mem _ he)]
    rfl

/-- The first access of a node is an event's, judged in the state on entry to
the node. -/
theorem first_event : ∀ (es : List (Ev Ty)) (k : Nat), (nodeAccessesFrom kw c k a es).head? = some sa →
    (es.dropLast.all fun e => !e.endsStep) = true → tailCallEnds es = true →
    ∃ pre e post i, es = pre ++ e :: post ∧ pre.foldl (fun s e => (evStep c s e).1) a = a ∧
      (evAccesses kw c a i e).head? = some sa
  | [], _, h, _, _ => by cases h
  | e :: es, k, h, goes, ends => by
    rw [nodeAccessesFrom] at h
    rcases head_append h with h | ⟨quiet, h⟩
    · exact ⟨[], e, es, k, rfl, rfl, h⟩
    cases es with
    | nil => cases h
    | cons x es =>
      simp only [List.dropLast_cons_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at goes
      cases tail : e.isTailCall with
      | true =>
        rw [exits_quiet (x :: es) _ _ (RowTail.tail_split tail [] ends).2] at h
        cases h
      | false =>
        have same := quiet_step quiet goes.1 tail
        rw [same] at h
        obtain ⟨pre, y, post, i, eq, fold, here⟩ := first_event (x :: es) (k + 1) h goes.2 (ends_rest ends tail)
        exact ⟨e :: pre, y, post, i, by rw [eq]; rfl, by rw [List.foldl_cons, same]; exact fold, here⟩

end Static

/-! ## What the store holds at the first access -/

section Store
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {val : Valuation}

omit [DecidableEq Ty] in
/-- Each descriptor word of a storage that is there exists and holds a value. -/
theorem word_there {q : Place} {S : Ty} {i : Nat} (good : FormedFit.Good tc s rt [] q)
    (base : RowEdit.storageAt tc s rt q = some S) (lt : i < Layout.slots) :
    s.placeExists (q.below [i]) = true ∧ s.holds (q.below [i]) = true := by
  obtain ⟨ty, plain, e, he⟩ := RowEdit.storage_facts base
  obtain ⟨pq, fit⟩ := good S ty
  obtain ⟨v, hg, hf⟩ := holdsFit_get fit (by simp [exemptUnder])
  simp only [exemptUnder, List.filterMap_nil] at hf
  simp only [Bool.or_eq_false_iff] at plain
  obtain ⟨hp, tag, ps, rfl⟩ := FitEdit.agg_of_fit plain.1 plain.2 hf
  have words : ∃ w0 w1 w2 rest, ps = .full w0 (.full w1 (.full w2 rest)) := by
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, he] at hf
    have body := hf.2
    cases hk : tc.keyed S with
    | true =>
      simp only [hk, ↓reduceIte] at body
      split at body
      · exact ⟨_, _, _, _, rfl⟩
      · cases body
    | false =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at body
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := window_form body.1
      cases eq
      exact ⟨_, _, _, _, rfl⟩
  obtain ⟨w0, w1, w2, rest, rfl⟩ := words
  have bound : i < 3 := lt
  have part : ∃ w, (Parts.full w0 (.full w1 (.full w2 rest))).get? i = some (some w) := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact ⟨w0, rfl⟩
    · exact ⟨w1, rfl⟩
    · exact ⟨w2, rfl⟩
  obtain ⟨w, hw⟩ := part
  refine ⟨FormedFit.child_exists pq hg (by simp only [Parts.length]; omega), ?_⟩
  simp [Store.holds, RowHeldFit.get_part hg hw]

/-- A place resolved from a root that is there, at the type written, exists
under that root and holds a value. -/
theorem place_there (law : LawfulCells tc) {c : Ctx Ty} (cells : c.tc = tc) {act : ActId} {p : RPlace Ty}
    {q0 W : Place} {sel : Sel} {acc : Access} (at_ : acc.place = W)
    (through : holderOf c p = none) (parts : namesPart p = false)
    (start : rootSel (formationStore s s act p.root) act p.root = some (.one q0))
    (good : .deref ∉ p.steps → FormedFit.Good tc s rt [] q0)
    (fresh : RowEdit.fresh c val s s rt act [] p = some sel) (mem : W ∈ sel.places)
    (typed : RowEdit.editTyped c s rt acc p = true) :
    W.root = q0.root ∧ s.placeExists W = true ∧ s.holds W = true := by
  subst cells
  unfold RowEdit.fresh at fresh
  rw [RowTail.resolve_split] at fresh
  have written : (writtenSteps c p).2 = p.steps := by simp [writtenSteps, through]
  have begin_ : RowTail.startSel c (formationStore s s act p.root) act [] p = some (.one q0) := by
    simp only [RowTail.startSel, through]
    exact start
  rw [written, begin_] at fresh
  have plain : .deref ∉ p.steps := by
    intro bad
    rw [RowTail.fresh_fold_deref _ _ bad] at fresh
    cases fresh
  refine ⟨RowTail.under_places (RowTail.fold_under _ (.one q0) sel rfl plain (RowEdit.fresh_fold _ _ fresh)) mem, ?_⟩
  have no : ∀ t w, StepR.part t w ∉ p.steps := by
    intro t w bad
    have : namesPart p = true := List.any_eq_true.mpr ⟨_, bad, rfl⟩
    rw [parts] at this
    cases this
  have walk : ∀ (ss : List (StepR Ty)) {z : Sel}, (∀ x ∈ ss, x ∈ p.steps) →
      ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep c.tc val s rt x a) (some (.one q0)) = some z →
      ∀ d ∈ z.places, FormedFit.Good c.tc s rt [] d := by
    intro ss z sub h d hd
    exact (FormedFit.walk law (r0 := d.root) (R := True) (K := []) (fun _ q u _ _ _ _ bad => by simp [exemptUnder] at bad)
      ss (.one q0) h (fun t w m => no t w (sub _ m))
      (fun d' hd' _ => ⟨trivial, by rw [List.mem_singleton.mp hd']; exact good plain⟩) d hd rfl).2
  by_cases last : ∃ i, p.steps.getLast? = some (.measure i)
  · obtain ⟨i, last⟩ := last
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp last
    rw [hys, List.foldl_append] at fresh
    simp only [List.foldl_cons, List.foldl_nil] at fresh
    obtain ⟨z, hz, one⟩ := Option.bind_eq_some_iff.mp fresh
    have goods := walk ys (fun x hx => by rw [hys]; exact List.mem_append_left _ hx) hz
    unfold RowEdit.freshStep at one
    split at one
    · rename_i parent
      unfold formationStep at one
      split at one
      · cases z with
        | one q =>
          simp only [RowEdit.parentFits, Bool.and_eq_true, decide_eq_true_eq] at parent
          obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp parent.1
          simp only [selStep, Option.some.injEq] at one
          subst one
          rw [List.mem_singleton.mp mem]
          exact word_there (goods q (List.mem_singleton_self q)) hS parent.2
        | elems b es => simp [selStep] at one
      · cases one
    · cases one
  · have nm : ∀ i, p.steps.getLast? ≠ some (.measure i) := fun i h => last ⟨i, h⟩
    have some_ : ∃ t, c.body.placeTy c.tc p = some t := by
      cases ht : c.body.placeTy c.tc p with
      | some t => exact ⟨t, rfl⟩
      | none =>
        unfold RowEdit.editTyped at typed
        split at typed <;> split at typed <;> first
          | exact absurd ‹_› (nm _)
          | simp [ht] at typed
    obtain ⟨t, ht⟩ := some_
    have ta := RowShape.edit_address typed nm ht
    rw [at_] at ta
    obtain ⟨there, fit⟩ := walk p.steps (fun _ h => h) fresh W mem t ta
    exact ⟨there, holds_of_holdsFitExcept_nil fit⟩

end Store

end FirstAccess

/-! ## The theorem -/

/-- Whether what row `row` does first is defined in store `s`: an access goes
on, and a reason the row gives is none of chapter 7's. -/
def Row.StartsDefined {P : Type} (r : StrandReach) (row : Row P) (s : Store) : Prop :=
  match row.attempt r with
  | .access a _ => ∃ added next t, RowAdvance r row s a added next t
  | .outside why => stuckOwner why ≠ some .ownership
  | .finish => True

/-- OWN-1, OWN-17, REF-2 and FN-10: in a race-free execution of code that
realizes an accepted program and attempts what its nodes do, no row of a
running frame is stuck at its first access, a transfer's included. It is the
part of `RowStopsExcluded` that the frame invariant alone gives. -/
def FirstAccessesDefined : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty),
    RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val →
    ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val →
    constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true →
    RaceFreeRuns R.code R.env → RowsAttemptTheirNode R → transfersFollowTailCalls R.prog = true →
    programPlacesNamed R.tc R.pr R.prog = true →
    ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P), RunningFrame R.code R.env m s st f →
      (Code.rowAt R.code f.point f.act).StartsDefined st.reach m.store

namespace FirstAccess

section Run
variable {P : Type} {r : StrandReach} {row : Row P} {s : Store} {acc : Access} {v : Option Held}

/-- A check of a whole row holds at its start. -/
theorem attempts_start {check : Row P → Store → List RowEvent → Bool} (h : row.attemptsAll r check s [] = true) :
    check row s [] = true := by
  cases row <;> simp only [Row.attemptsAll] at h <;> first
    | exact h
    | exact (Bool.and_eq_true_iff.mp h).1

/-- An access at a place that is there, and that its root admits, goes on. -/
theorem goes_on (starts : row.attempt r = .access acc v) (plain : acc.claim = false)
    (there : s.placeExists acc.place = true) (full : acc.kind ≠ .write → s.holds acc.place = true)
    (whole : acc.kind = .write → acc.place.path = [])
    (admits : (∃ a x, acc.place.root = .binding a x) ∨ ∃ x, acc.place.root = .constant x ∧ acc.kind = .read) :
    ∃ added next t, RowAdvance r row s acc added next t := by
  have defined : ∀ holding, acc.defined s holding = true := by
    intro holding
    unfold Access.defined
    have held : (acc.kind == .write || s.holds acc.place) = true := by
      by_cases w : acc.kind = .write
      · simp [w]
      · simp [full w]
    have root : acc.admitted holding = true := by
      unfold Access.admitted
      rcases admits with ⟨a, x, e⟩ | ⟨x, e, k⟩ <;> simp [*]
    simp [there, held, root]
  cases row with
  | read p k =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (full (by simp))
    exact ⟨_, _, _, .read rfl (defined _) hx⟩
  | consume p k mark =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    have holds := full (by simp)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp holds
    obtain ⟨t, ht⟩ := put_none holds
    exact ⟨_, _, _, .consume rfl (defined _) hx ht⟩
  | write p x next =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    have root := whole rfl
    exact ⟨_, _, s.setRoot (p.redirectBy r.redirect).root (some x), .write rfl (defined _) (by
      simp only at root
      simp only [Store.put, root])⟩
  | claim p u k =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    cases plain
  | outside => cases starts
  | finish => cases starts

/-- A binding of an activation that exists is a place. -/
theorem binding_there {act : ActId} (alive : act ∈ s.acts) (x : String) :
    s.placeExists (Place.binding act x) = true := by
  simp [Store.placeExists, Store.rootExists, Place.binding, alive]

end Run

section Frame
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {fn j : Nat} {b : Body Ty} {a : AState Ty}

omit [Code C P] in
/-- A live binding of a running frame fits its declared type. -/
theorem live_fit (agree : frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true)
    {x : String} (live : x ∈ a.live) {t : Ty} (decl : b.decl? x = some (t, .own)) :
    holdsFitExcept R.tc m.store t (Place.binding f.act x) [] = true := by
  unfold frameAgrees fitsIn liveFit at agree
  simp only [Bool.and_eq_true, List.all_eq_true] at agree
  have here := agree.1.1.1.1.1 x live
  simpa only [decl] using here

omit [DecidableEq Ty] in
theorem own_decl {b : Body Ty} {x : String} (own : b.isOwn x = true) : ∃ t, b.decl? x = some (t, .own) := by
  unfold Body.isOwn at own
  cases hd : b.decl? x with
  | none => simp [hd] at own
  | some d =>
    obtain ⟨t, md⟩ := d
    simp [hd] at own
    exact ⟨t, by rw [own]⟩

omit [DecidableEq Ty] in
/-- A root of a running frame's own binding has a type only where the body
declares it own. -/
theorem decl_of_type (run : RunningFrame R.code R.env m s st f) (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) {x : String} {t : Ty}
    (ty : R.rootTy st.frames m.store (.binding f.act x) = some t) : b.decl? x = some (t, .own) := by
  obtain ⟨rest, stack⟩ := run.2.2.2.2.2
  simp only [Realized.rootTy, stackRootTy, stack, List.find?_cons, beq_self_eq_true, point, body, Option.bind_some] at ty
  cases hd : b.decl? x with
  | none => simp [hd] at ty
  | some d =>
    obtain ⟨t', md⟩ := d
    cases md with
    | own =>
      simp only [hd, Option.some.injEq] at ty
      rw [ty]
    | ref => simp [hd] at ty

end Frame

end FirstAccess

open FirstAccess in
theorem firstAccessesDefined (frames : FramesAgree) : FirstAccessesDefined := by
  intro C P Ty _ _ R real holds consts free attempt transfers named m s st f run
  have all : R.ReachableFrames := by
    intro u reach
    exact frames C P Ty R u ⟨real, holds, reach.2.2.1, ExitHistory.recording reach, free u reach.2.2.1, consts⟩
  have reach : R.Reached m := ⟨real, holds, run.1, consts⟩
  have premises : R.premises m := ⟨real, holds, run.1, ExitHistory.recording reach, free m run.1, consts⟩
  obtain ⟨fn, j, point, _⟩ := realizes_at real run
  have runs : R.runs m st f fn j := ⟨premises, ⟨s, run⟩, point⟩
  obtain ⟨c, a, node, here⟩ := nodeAt_running runs
  have check := attempts_start (attempt m s st f fn j c a node run point here)
  have form := nodeFormed_of_programFormed real.2.1 here
  have law : LawfulCells R.tc := real.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨b, body, input, atNode, rfl⟩ := nodeAt?_some here
  have state : R.stateAt fn j = some a := Realized.stateAt_of body input
  have agree := frameAgrees_running frames runs body state
  have prepared := TransferArguments.prepared all transfers reach run
  unfold Row.StartsDefined
  unfold attemptRealizes at check
  simp only [Bool.and_eq_true] at check
  have next := check.2
  cases starts : (Code.rowAt R.code f.point f.act).attempt st.reach with
  | finish => trivial
  | outside why =>
    simp only [starts] at next
    simpa using next
  | access acc value =>
    simp only [starts, Bool.and_eq_true, Bool.not_eq_true'] at next ⊢
    obtain ⟨plain, next⟩ := next
    obtain ⟨sa, first, fits⟩ := any_witness next
    simp only [Bool.and_eq_true] at fits
    obtain ⟨⟨matched, held⟩, _⟩ := fits
    have first : (nodeAccesses (keyWidths (R.val m f)) (ctxAt R.tc (R.pr fn) b j) a node.evs).head? = some sa := by
      rw [List.head?_eq_getElem?]
      exact first
    unfold nodeFormed at form
    simp only [Bool.and_eq_true] at form
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨goes, _⟩, ends⟩, _⟩, _⟩, _⟩, _⟩, _⟩, alone⟩, _⟩, owned⟩ := form
    simp only [accessMatches, Bool.and_eq_true] at matched
    obtain ⟨⟨⟨kind, _⟩, _⟩, located⟩ := matched
    have kind : acc.kind = sa.kind := beq_iff_eq.mp kind
    have atBinding : ∀ {x : String}, sa.locs = [bindingLoc x] → acc.place = Place.binding f.act x := by
      intro x hx
      rw [hx] at located
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at located
      exact RowTail.bindingLoc_place located.1
    have live_holds : ∀ {x : String}, x ∈ a.live → m.store.holds (Place.binding f.act x) = true := by
      intro x hx
      obtain ⟨t, decl⟩ := own_decl (List.all_eq_true.mp owned x hx)
      exact holds_of_holdsFitExcept_nil (live_fit agree hx decl)
    obtain ⟨pre, e, post, k, split, fold, head⟩ := first_event node.evs 0 first goes ends
    have mem : e ∈ node.evs := by rw [split]; simp
    have typed := callsTyped_at real.2.2.2.1 body (List.mem_of_getElem? atNode) mem
    cases moves : e.isTransfer with
    | true =>
      cases e <;> try contradiction
      rename_i callee n
      have count : n = b.params.length := by
        have := typed.1
        simp only [evTyped, Bool.and_eq_true, beq_iff_eq] at this
        exact this.2
      have trans : TransferArguments.Transfers b j :=
        ⟨node, atNode, List.any_eq_true.mpr ⟨_, mem, rfl⟩⟩
      cases n with
      | zero => cases head
      | succ n =>
        simp only [evAccesses, List.range_succ_eq_map, List.flatMap_cons, List.cons_append, List.head?_cons,
          Option.some.injEq] at head
        subst head
        have there := atBinding rfl
        have full := prepared.2 fn j b point body trans 0 (by omega)
        refine goes_on starts plain ?_ (fun _ => ?_) (fun w => ?_) (.inl ⟨f.act, tempName "arg" 0, ?_⟩)
        · rw [there]; exact binding_there prepared.1 _
        · rw [there]; exact full
        · rw [kind] at w; cases w
        · rw [there]; rfl
    | false =>
      have accept := running_event_not_rejected runs body atNode state pre e post split
      have names := RowOwners.evs_check _ named body atNode input split
      simp only [fold] at accept names
      simp only [Bool.and_eq_true, List.all_eq_true] at names
      obtain ⟨⟨roots, captured⟩, _⟩ := names
      have cover := real.2.2.2.2.2.1
      unfold rowsCover at cover
      have rows := RowOwners.evs_check _ (Bool.and_eq_true_iff.mp cover).2 body atNode input split
      simp only [fold] at rows
      have symsLive : ∀ i ∈ e.captures, ∀ x, b.syms.find? (·.1 == i) = some x → a.readable x.2 = true := by
        intro i hi x hx
        have := captured i hi
        rw [hx] at this
        simpa using this
      have shape : First (ctxAt R.tc (R.pr fn) b j) a sa := by
        refine first_of_event (prog := R.prog) (fn := fn) moves accept typed.1 (fun p hp => ⟨typed.2.1 p hp, ?_, ?_⟩)
          (fun p f args ws eq x hx => ?_) symsLive head
        · have := roots p (List.mem_append_left _ hp)
          split at this
          · rename_i x hx
            exact .inl ⟨x, hx⟩
          · rename_i x hx
            exact .inr ⟨x, hx⟩
          · cases this
        · intro q hq i hi
          exact symsLive i (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, List.mem_append_left _ hp, List.mem_flatMap.mpr ⟨q, hq, hi⟩⟩))
        · subst eq
          obtain ⟨root, steps⟩ := p
          subst hx
          have under := (Bool.and_eq_true_iff.mp rows).2
          have path : resolve a ⟨.constant x, steps⟩ = [.path ⟨.constant x, steps⟩] := by cases steps <;> rfl
          simp only [path] at under
          simp [underRow, Loc.root] at under
      have bound : ∀ {x : String}, acc.place = Place.binding f.act x →
          (acc.kind ≠ .write → m.store.holds (Place.binding f.act x) = true) →
          ∃ added next t, RowAdvance st.reach (Code.rowAt R.code f.point f.act) m.store acc added next t := by
        intro x there full
        refine goes_on starts plain ?_ (fun nw => ?_) (fun _ => ?_) (.inl ⟨f.act, x, ?_⟩)
        · rw [there]; exact binding_there prepared.1 _
        · rw [there]; exact full nw
        · rw [there]; rfl
        · rw [there]; rfl
      cases shape with
      | write x => exact bound (atBinding rfl) (fun nw => absurd kind nw)
      | whole x locs =>
        refine bound (x := x) ?_ (fun nw => absurd kind nw)
        simp only [accessHeld] at held
        split at held
        · rename_i sel fresh
          have eq : sel = .one (Place.binding f.act x) := by
            simpa [RowEdit.fresh, resolvePlaceWith, wholeOf, rootSel, eq_comm] using fresh
          subst eq
          exact List.mem_singleton.mp (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp held).1)
        · cases held
      | @held x _ valid =>
        refine bound (atBinding rfl) (fun _ => ?_)
        obtain ⟨g, found, ok⟩ := valid
        obtain ⟨v, _, root, _⟩ := holder_of_frameAgrees agree (List.mem_of_find?_eq_some found) ok
        have name : g.name = x := by simpa using List.find?_some found
        rw [name] at root
        simp [Store.holds, Store.get?, Place.binding, root]
      | live alive => exact bound (atBinding rfl) (fun _ => live_holds alive)
      | @at_ kind' locs mark p nw through parts owner root =>
        have nw' : acc.kind ≠ .write := by rw [kind]; exact nw
        simp only [accessHeld] at held
        split at held
        · rename_i sel fresh
          simp only [Bool.and_eq_true] at held
          have inside : acc.place ∈ sel.places := List.contains_iff_mem.mp held.1
          rcases root with ⟨x, hx⟩ | ⟨x, hx, rd⟩
          · have start : rootSel (formationStore m.store m.store f.act p.root) f.act p.root =
                some (.one (Place.binding f.act x)) := by rw [hx]; rfl
            have there := place_there law rfl rfl through parts start (fun plainSteps => ?_) fresh inside held.2
            · exact goes_on starts plain there.2.1 (fun _ => there.2.2) (fun w => absurd w nw')
                (.inl ⟨f.act, x, there.1⟩)
            · intro u hu
              have ty : R.rootTy st.frames m.store (.binding f.act x) = some u := by
                simpa [Realized.rootTy, RowEdit.addressTy, RowEdit.route, Place.binding] using hu
              have decl := decl_of_type run point body ty
              have own : ownRoot (ctxAt R.tc (R.pr fn) b j) p = some x := by
                simp [ownRoot, hx, ctxAt, Body.isOwn, decl, plainSteps]
              exact ⟨binding_there prepared.1 _, live_fit agree (owner plainSteps x own) decl⟩
          · have start : rootSel (formationStore m.store m.store f.act p.root) f.act p.root =
                some (.one ⟨.constant x, []⟩) := by rw [hx]; rfl
            have there := place_there law rfl rfl through parts start (fun _ => ?_) fresh inside held.2
            · exact goes_on starts plain there.2.1 (fun _ => there.2.2) (fun w => absurd w nw')
                (.inr ⟨x, there.1, kind.trans rd⟩)
            · intro u hu
              have ty : R.rootTy st.frames m.store (.constant x) = some u := by
                simpa [Realized.rootTy, RowEdit.addressTy, RowEdit.route] using hu
              exact ⟨rfl, constantsHeld_fit (constantsHeld_reached consts run.1) ty⟩
        · cases held

end Kernel
