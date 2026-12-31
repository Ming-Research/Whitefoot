module

public import Whitefoot.ConcurrencyProof.BesideObjects
public import Whitefoot.ConcurrencyProof.JoinLaunch
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.SourceCopies
public import Whitefoot.SourceCellHandles
public import Whitefoot.SourceHandles

@[expose] public section


namespace Kernel.MemberEntry
open HandleCount StrandCount StrandJoins Strands

/-- Preserve multiplicities even if two arguments bind the same name. -/
private theorem bindCounts (a : ActId) (o : ObjId) (args : Launch.Args) (s : Store)
    (unique : Unique s) (empty : ∀ name, heldCount o (s.root? (.binding a name)) = 0)
    (free : ∀ x ∈ args, x.2.handleList = []) :
    Unique (bindArgs s a args) ∧
    (storeHandles (bindArgs s a args)).count o = (storeHandles s).count o ∧
    ∀ r, (∀ name, r ≠ .binding a name) → (bindArgs s a args).root? r = s.root? r := by
  suffices ∀ (t : Store), Unique t → (∀ name, heldCount o (t.root? (.binding a name)) = 0) →
      let u := args.foldl (fun z x => z.setRoot (.binding a x.1) (some x.2)) t
      Unique u ∧ (storeHandles u).count o = (storeHandles t).count o ∧
      ∀ r, (∀ name, r ≠ .binding a name) → u.root? r = t.root? r from
    this (s.beginActivation a) unique empty
  induction args with
  | nil => exact fun _ h _ => ⟨h, rfl, fun _ _ => rfl⟩
  | cons x xs ih =>
    intro t h clear
    have no := free x List.mem_cons_self
    have one := set_count h (.binding a x.1) (some x.2) o
    rw [clear] at one
    simp only [heldCount, no, List.count_nil, Nat.add_zero] at one
    have next := ih (fun z hz => free z (List.mem_cons_of_mem _ hz)) _
      (unique_set h (.binding a x.1) (some x.2)) (by
        intro name
        by_cases eq : name = x.1
        · subst name
          rw [Store.root?_setRoot_same]
          simp [heldCount, no]
        · rw [Store.root?_setRoot_ne _ _ _ _ (by simp [eq])]
          exact clear name)
    exact ⟨next.1, next.2.1.trans one, fun r ne =>
      (next.2.2 r ne).trans (Store.root?_setRoot_ne _ _ _ _ (ne _))⟩

variable {P : Type}

structure CleanArgs (a : String × Held) : Prop where
  plain : a.2.Plain
  free : a.2.handleList = []

theorem batchStore (s z : StrandId) (site : Nat) (cs : List Cell) (r : StrandReach)
    (extra : ∀ x ∈ Launch.copies cs, CleanArgs x) (o : ObjId)
    (es : Launch.Entries P) (m : Machine P) (k : Nat)
    (clean : ∀ e ∈ es, ∀ x ∈ e.2, CleanArgs x)
    (plain : StorePlain m.store) (unique : Unique m.store)
    (empty : ∀ i, (m.counts z).started ≤ i → ∀ name,
      m.store.root? (.binding (z ++ [i], 0) name) = none) :
    let u := (startMembers m s z site cs r k es).1
    StorePlain u.store ∧ (storeHandles u.store).count o = (storeHandles m.store).count o ∧
      u.objects = m.objects ∧ u.ended = m.ended := by
  induction es generalizing m k with
  | nil => exact ⟨plain, rfl, rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    let a : ActId := (z ++ [(m.counts z).started], 0)
    let u := startNext m s z site cs r k pt args
    have bound : u.store = bindArgs m.store a (args ++ Launch.copies cs) := by
      unfold u startNext
      rw [Machine.emit_store]
      rfl
    have count : (u.counts z).started = (m.counts z).started + 1 := by
      simp [u, startNext, Machine.counts, Machine.emit_origins, startBase, Machine.setCounts]
    have keep : u.objects = m.objects ∧ u.ended = m.ended := by
      unfold u startNext Machine.emit
      split <;> exact ⟨rfl, rfl⟩
    have all : ∀ x ∈ args ++ Launch.copies cs, CleanArgs x := fun x hx =>
      (List.mem_append.mp hx).elim (clean _ List.mem_cons_self x) (extra x)
    have b := bindCounts a o _ m.store unique
      (fun name => by unfold a; rw [empty _ (Nat.le_refl _)]; rfl) (fun x hx => (all x hx).free)
    have more := ih u (k+1) (fun e he => clean e (List.mem_cons_of_mem _ he))
      (by rw [bound]; exact plain.bind fun x hx => (all x hx).plain)
      (by rw [bound]; exact b.1) (by
        intro i hi name
        rw [count] at hi
        rw [bound, b.2.2, empty _ (by omega)]
        intro w
        simp [a, show i ≠ (m.counts z).started by omega])
    exact ⟨more.1, more.2.1.trans (by rw [bound]; exact b.2.1),
      more.2.2.1.trans keep.1, more.2.2.2.trans keep.2⟩

/-- A joining parent adds claims only on the fresh ids. Inherited access
in a child's within list does not make it a second holder. -/
theorem batchHands {xs : List (Strand P)} {st : Strand P} {z : StrandId} {d : Nat}
    {es : Launch.Entries P} {cs : List Cell} {q : P}
    (mem : st ∈ xs) (mode : st.mode = .run)
    (fresh : ∀ y ∈ xs, y.id ∉ Launch.column (Launch.childId z) d es)
    (o : ObjId) :
    let extra := Launch.column (Launch.childStrand st.id z cs st.reach) d es
    let parent := { Launch.tick st with mode := .joining (Launch.column (Launch.childId z) d es) cs q }
    (setL (xs ++ extra) parent |>.map Strand.id).Nodup →
    hands (setL (xs ++ extra) parent) o = hands xs o := by
  intro extra parent nd
  rw [setL_ids] at nd
  have no : ∀ S ∈ extra, S.result = none ∧ S.holding = [] ∧ S.mode = .run ∧ kids S = [] := by
    intro S h
    obtain ⟨_, _, _, rfl⟩ := Launch.columnMem h
    exact ⟨rfl, rfl, rfl, rfl⟩
  have empty : claimed extra = [] := by
    exact List.flatMap_eq_nil_iff.mpr fun x hx => (no x hx).2.2.2
  have keep : ∀ y ∈ xs, y.id ∈ claimed xs ↔ y.id ∈ claimed (setL (xs ++ extra) parent) := by
    intro y hy
    obtain ⟨l, r, split, set⟩ := split_set nd (st' := parent) (List.mem_append_left extra mem) rfl
    have old : claimed xs = claimed (xs ++ extra) := by rw [claimed_append, empty, List.append_nil]
    rw [old, set, split, claimed_append, claimed_append, claimed_cons, claimed_cons]
    simp [kids, mode, parent, Launch.tick, awaited, fresh y hy]
  have h := hands_set nd mem (st' := parent) rfl
    (fun x hx => ⟨(no x hx).1, (no x hx).2.1, (no x hx).2.2.1⟩)
    (fun y hy _ => keep y hy) o
  have same : part (claimed xs) st o = part (claimed (setL (xs ++ extra) parent)) parent o := by
    have marks : mark st o = mark parent o := by simp [mark, mode, parent, Launch.tick, Mode.begun]
    unfold part
    rw [marks]
    change (if st.id ∈ claimed xs then heldCount o st.result else 0) + _ =
      (if st.id ∈ claimed (setL (xs ++ extra) parent) then heldCount o st.result else 0) + _
    simp only [keep st mem]
  exact Nat.add_right_cancel (h.trans (congrArg (hands xs o + ·) same.symm))

end Kernel.MemberEntry
