module

public import Whitefoot.DescribeProof.Forms.Returning.Quiet
public import Whitefoot.DescribeProof.Forms.RowEnd
public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.DescribeProof.Forms.Unreferred

/-!
# The slots a return keeps its values in (part L8, #2124)

A return that owes more than its values writes them into hidden bindings
first, which no act names (`hiddenSlots`). Such writes change nothing the
arrival has: the store they leave agrees with the one before them but at these
bindings, and since no reference selects a place of one, every other reference
stays as valid as it was (`does_slots`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

/-- What a row comes to, said weaker. -/
theorem Does.weaken {P : Type} {r : StrandReach} {Post Post' : Store → List RowEvent → Control P → Prop} {Site : Prop}
    {row : Row P} {t : Store} {acc : List RowEvent} (h : Does r Post Site row t acc)
    (less : ∀ t events c, Post t events c → Post' t events c) : Does r Post' Site row t acc :=
  ⟨fun t' events c eq => less _ _ _ (h.1 t' events c eq), h.2⟩

/-- Hidden bindings `names` of the activation `act` that no reference selects a
place of, neither one the trace holds nor one the row from `start` makes. -/
structure ReturnSlotsUnselected {P : Type} (m : Machine P) (r : StrandReach) (start : Row P) (act : ActId) (names : List String) :
    Prop where
  trace : ∀ x ∈ names, Unreferred m.trace (.binding act x)
  records : ∀ x ∈ names, ∀ next t acc, RowPrefix r start m.store next t acc → RefsApart (.binding act x) acc

theorem ReturnSlotsUnselected.after {P : Type} {m : Machine P} {r : StrandReach} {start : Row P} {act : ActId} {names : List String}
    (h : ReturnSlotsUnselected m r start act names) {s : StrandId} {next : Row P} {t : Store} {acc : List RowEvent}
    (path : RowPrefix r start m.store next t acc) :
    ∀ x ∈ names, Unreferred (m.emit s (acc.map RowEvent.toEvKind)).trace (.binding act x) := fun x mem =>
  unreferred_emit (h.trace x mem) (h.records x mem _ _ _ path)

theorem ReturnSlotsUnselected.fewer {P : Type} {m : Machine P} {r : StrandReach} {start : Row P} {act : ActId}
    {names names' : List String} (h : ReturnSlotsUnselected m r start act names) (sub : ∀ x ∈ names', x ∈ names) :
    ReturnSlotsUnselected m r start act names' :=
  ⟨fun x mem => h.trace x (sub x mem), fun x mem => h.records x (sub x mem)⟩

/-- A slot keeps its old value or receives the one written to it. Each
write to that slot in this sequence must give the same value. -/
def SlotWrites (act : ActId) (ps : List (String × Held)) (t u : Store) : Prop :=
  ∀ x v, (∀ p ∈ ps, p.1 = x → p.2 = v) →
    ((x, v) ∈ ps ∨ t.root? (.binding act x) = some v) → u.root? (.binding act x) = some v

theorem SlotWrites.cons {act : ActId} {ps : List (String × Held)} {t u : Store} {x : String} {h : Held}
    (tail : SlotWrites act ps (t.setRoot (.binding act x) (some h)) u) :
    SlotWrites act ((x, h) :: ps) t u := by
  intro y v agree prior
  apply tail y v (fun p mem => agree p (List.mem_cons_of_mem _ mem))
  by_cases eq : x = y
  · have same : h = v := agree _ List.mem_cons_self eq
    subst y
    exact .inr ((Store.root?_setRoot_self _ _ _).trans (congrArg some same))
  · rcases prior with mem | got
    · exact .inl ((List.mem_cons.1 mem).resolve_left fun e => eq (Prod.mk.inj e).1.symm)
    · exact .inr ((Store.root?_setRoot_other _ _ (fun e => eq (Root.binding.inj e).2.symm)).trans got)

/-- A row that writes values into such bindings goes on with a store that
agrees with the one before but there, every reference at another root as valid
as it was. -/
theorem does_slots {P : Type} {m : Machine P} {s : StrandId} {act : ActId} {r : StrandReach} (plain : r.redirect = [])
    {start next : Row P} {names : List String} (apart : ReturnSlotsUnselected m r start act names)
    {Post : Store → List RowEvent → Control P → Prop} {Site : Prop} :
    ∀ (ps : List (String × Held)), (∀ p ∈ ps, p.1 ∈ names) → ∀ {t : Store} {acc : List RowEvent},
      RowPrefix r start m.store (writeAll (ps.map fun p => (Place.binding act p.1, p.2)) next) t acc →
      (∀ t1 more, RowPrefix r start m.store next t1 (acc ++ more) → Beside act names t t1 →
        SlotWrites act ps t t1 →
        (∀ q, (∀ x ∈ names, q ≠ Root.binding act x) →
          refValid (m.emit s ((acc ++ more).map RowEvent.toEvKind)).trace q =
            refValid (m.emit s (acc.map RowEvent.toEvKind)).trace q) →
        Does r Post Site next t1 (acc ++ more)) →
      Does r Post Site (writeAll (ps.map fun p => (Place.binding act p.1, p.2)) next) t acc
  | [], _, t, acc, path, rest => by
    have written : SlotWrites act [] t t := fun _ _ _ h => h.resolve_left (by simp)
    have go := rest t [] (by rw [List.append_nil]; exact path) (.refl _) written (fun q _ => by rw [List.append_nil])
    rw [List.append_nil] at go
    exact go
  | (x, h) :: ps, inside, t, acc, path, rest => by
    have own : x ∈ names := inside (x, h) List.mem_cons_self
    have same : (Place.binding act x).redirectBy r.redirect = Place.binding act x := by rw [plain]; rfl
    have unwritten : ∀ why, whyWriteUndefined = why → stuckOwner why = some .operations → Site := by
      intro why eq owner
      rw [← eq, ownership_owns.2.2.2] at owner
      cases owner
    have path : RowPrefix r start m.store (.write (Place.binding act x) h
      (writeAll (ps.map fun p => (Place.binding act p.1, p.2)) next)) t acc := path
    show Does r Post Site (.write (Place.binding act x) h
      (writeAll (ps.map fun p => (Place.binding act p.1, p.2)) next)) t acc
    cases hd : ({ kind := .write, place := Place.binding act x } : Access).defined t r.writeHolding with
    | false =>
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd] at eq
      · cases eq
      · exact unwritten why (RowResult.stuck.inj eq)
    | true =>
      obtain ⟨t1, hp⟩ : ∃ t1, t.put (Place.binding act x) (some h) = some t1 := ⟨_, rfl⟩
      have made : some (t.setRoot (.binding act x) (some h)) = some t1 := hp
      have made : t.setRoot (.binding act x) (some h) = t1 := Option.some.inj made
      obtain ⟨added, isAdded⟩ : ∃ added, RowEvent.ofWrite { kind := .write, place := Place.binding act x }
          (Place.binding act x) h = added := ⟨_, rfl⟩
      have path1 := path.step
        (.write (a := { kind := .write, place := Place.binding act x }) (by rw [same]) hd hp)
      rw [isAdded] at path1
      have beside1 : Beside act names t t1 := by
        rw [← made]
        refine ⟨fun q ne => Store.root?_setRoot_other _ _ (ne x own), fun c n _ => ?_⟩
        have acts : (t.setRoot (.binding act x) (some h)).acts = t.acts := rfl
        rw [acts]
      have valid1 : ∀ q, (∀ x ∈ names, q ≠ Root.binding act x) →
          refValid (m.emit s ((acc ++ added).map RowEvent.toEvKind)).trace q =
            refValid (m.emit s (acc.map RowEvent.toEvKind)).trace q := by
        intro q ne
        refine valid_records_apart (x := .binding act x) added (fun ev mem => ?_) (apart.after path x own)
          fun p ts b mem => apart.records x own _ _ _ path1 p ts b (List.mem_append_right _ mem)
        rw [← isAdded] at mem
        rcases ofWrite_mem mem with rfl | ⟨ts, rfl⟩
        · exact .inr rfl
        · exact fun is => ne x own is.symm
      have go := does_slots plain apart ps (fun p mem => inside p (List.mem_cons_of_mem _ mem)) path1
        fun t2 more path2 beside written valid => by
          rw [← made] at written
          have go := rest t2 (added ++ more) (by rw [← List.append_assoc]; exact path2) (beside1.trans beside)
            written.cons fun q ne => by
              rw [← List.append_assoc]
              exact (valid q ne).trans (valid1 q ne)
          rw [← List.append_assoc] at go
          exact go
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hp, isAdded] at eq
      · exact go.1 t' events c eq
      · exact go.2 why eq

/-- The hidden bindings a return of `fn` keeps its values in. -/
def slotNames (fn : SourceFn) (pos : SPos) : List String :=
  (List.range fn.results.length).map fun i => hiddenName s!"ret{i}" pos

/-- Such bindings, each with its value. -/
theorem slots_pairs (act : ActId) (g : Nat → String) : ∀ (l : List Nat) (hs : List Held),
    (l.map fun i => Place.binding act (g i)).zip hs =
      ((l.zip hs).map fun q => (g q.1, q.2)).map fun p => (Place.binding act p.1, p.2)
  | [], _ => by simp
  | _ :: _, [] => rfl
  | i :: l, h :: hs => congrArg ((Place.binding act (g i), h) :: ·) (slots_pairs act g l hs)

theorem slots_inside (fn : SourceFn) (pos : SPos) (hs : List Held) :
    ∀ p ∈ ((List.range fn.results.length).zip hs).map fun q => (hiddenName s!"ret{q.1}" pos, q.2),
      p.1 ∈ slotNames fn pos := by
  intro p mem
  obtain ⟨q, there, rfl⟩ := List.mem_map.1 mem
  exact List.mem_map_of_mem (List.of_mem_zip there).1

end FormsProof

end Kernel
