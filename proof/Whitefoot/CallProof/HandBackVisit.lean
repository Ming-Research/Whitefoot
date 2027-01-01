module

public import Whitefoot.CallProof.HandBackAccess
public import Whitefoot.OwnProofs.RowSteps

/-! Locate an access of a member exit before testing whether its place
was passed. The prefix includes binding records, which do not contribute
to the access number. -/

@[expose] public section


namespace Kernel.CallProof

section
variable {P : Type} {reach : StrandReach} {x : ActId} {owner : String → ActId}
  {names : List String} {start : Row P} {initial u final : Store} {acc events : List RowEvent}

/-- Continue at the first unread name with the records and store left
by the preceding names. The first conclusion gives the suffix when the
access being sought is in the preceding read/write pair. -/
private theorem visitFrom (point : P)
    (pre : RowPrefix reach start initial (Row.handBackEach x owner names) u acc)
    (run : execRow reach (Row.handBackEach (P := P) x owner names) u acc =
      .ok final events (.ret [])) :
    (∃ tail, events = acc ++ tail) ∧
    (∀ n a, (RowEvent.accesses acc).length ≤ n → (RowEvent.accesses events)[n]? = some a →
      ∃ key ∈ names, ∃ now, start.storeBefore reach point initial n = some now ∧
        HandBackVisit reach x (owner key) key events n a now) := by
  induction names generalizing u acc with
  | nil =>
    rw [Row.handBackEach, execRow] at run
    cases run
    refine ⟨⟨[], (List.append_nil _).symm⟩, ?_⟩
    intro i b lower hit
    exact (Nat.not_lt_of_ge lower (List.getElem?_eq_some_iff.mp hit).1).elim
  | cons key keys ih =>
    let rd := handBackRead reach x key
    let wr := handBackWrite reach (owner key) key
    rw [Row.handBackEach] at pre run
    rw [execRow] at run
    split at run
    · rename_i v valid get
      have next := RowPrefix.step (a := rd) pre (.read (v := v) rfl valid get)
      split at run
      · rename_i skip
        simp only [ite_eq_left skip] at next
        obtain ⟨⟨tail, eq⟩, later⟩ := ih next run
        refine ⟨⟨_, eq.trans (List.append_assoc _ _ _)⟩, ?_⟩
        intro i b lower hit
        by_cases first : i = (RowEvent.accesses acc).length
        · rw [eq, RowEvent.accesses_append, RowEvent.accesses_append, List.append_assoc,
            List.getElem?_append_right lower, first, Nat.sub_self] at hit
          exact ⟨key, List.mem_cons_self, u, by rw [first]; exact pre.storeBefore,
            acc, tail, v, valid, get, .inl ⟨skip, eq, first, (Option.some.inj hit).symm⟩⟩
        have bound : (RowEvent.accesses (acc ++ [.access rd none])).length ≤ i := by
          rw [RowEvent.accesses_append, List.length_append]
          exact Nat.lt_of_le_of_ne lower (Ne.symm first)
        obtain ⟨k, mem, rest⟩ := later i b bound hit
        exact ⟨k, List.mem_cons_of_mem _ mem, rest⟩
      · rename_i keep
        simp only [ite_eq_right keep] at next
        rw [execRow] at run
        split at run
        · rename_i after writable put
          have written := RowPrefix.step (a := wr) next (.write rfl writable put)
          obtain ⟨⟨tail, eq⟩, later⟩ := ih written run
          refine ⟨⟨_, eq.trans ((List.append_assoc _ _ _).trans (List.append_assoc _ _ _))⟩, ?_⟩
          intro i b lower hit
          have one : RowEvent.accesses (RowEvent.ofWrite wr wr.place v) = [wr] := by
            unfold RowEvent.ofWrite
            split <;> rfl
          have list : events = acc ++ [.access rd none] ++ RowEvent.ofWrite wr wr.place v ++ tail := eq
          have atIndex := hit
          rw [list, RowEvent.accesses_append, RowEvent.accesses_append, RowEvent.accesses_append,
            one, List.append_assoc, List.append_assoc, List.getElem?_append_right lower] at atIndex
          by_cases first : i = (RowEvent.accesses acc).length
          · rw [first, Nat.sub_self] at atIndex
            refine ⟨key, List.mem_cons_self, u, ?_, acc, tail, v, valid, get,
              .inr ⟨Bool.eq_false_iff.mpr keep, writable, ⟨after, put⟩, list,
                .inl ⟨first, (Option.some.inj atIndex).symm⟩⟩⟩
            rw [first]
            exact pre.storeBefore
          by_cases second : i = (RowEvent.accesses acc).length + 1
          · rw [show i - (RowEvent.accesses acc).length = 1 by omega] at atIndex
            refine ⟨key, List.mem_cons_self, u, ?_, acc, tail, v, valid, get,
              .inr ⟨Bool.eq_false_iff.mpr keep, writable, ⟨after, put⟩, list,
                .inr ⟨second, (Option.some.inj atIndex).symm⟩⟩⟩
            have beforeWrite := next.storeBefore (point := point)
            rw [RowEvent.accesses_append, List.length_append] at beforeWrite
            rw [second]
            exact beforeWrite
          have bound : (RowEvent.accesses (acc ++ [.access rd none] ++
              RowEvent.ofWrite wr wr.place v)).length ≤ i := by
            rw [RowEvent.accesses_append, one, RowEvent.accesses_append,
              List.length_append, List.length_append]
            change (RowEvent.accesses acc).length + 1 + 1 ≤ i
            omega
          obtain ⟨k, mem, rest⟩ := later i b bound hit
          exact ⟨k, List.mem_cons_of_mem _ mem, rest⟩
        · cases run
    · cases run

/-- Equality of the executable rows determines the owner on the listed
names only. Compare their continuations on a reference to an object so
that the write is visible even for a name skipped in the actual run. -/
theorem handBack_owner_eq {other : String → ActId} {keys : List String}
    (same : Row.handBackEach (P := P) x owner names = Row.handBackEach x other keys)
    (key : String) (mem : key ∈ names) : key ∈ keys ∧ owner key = other key := by
  induction names generalizing keys with
  | nil => cases mem
  | cons hd tl ih =>
    cases keys with
    | nil => rw [Row.handBackEach, Row.handBackEach] at same; cases same
    | cons k ks =>
      simp only [Row.handBackEach] at same
      obtain ⟨place, cont⟩ := Row.read.inj same
      have keyEq : hd = k := (Root.binding.inj (congrArg Place.root place)).2
      subst k
      have puts := congrFun cont (.ref ⟨.state ([], 0), []⟩)
      change Row.write (Place.binding (owner hd) hd) (.ref ⟨.state ([], 0), []⟩) (Row.handBackEach x owner tl) =
        Row.write (Place.binding (other hd) hd) (.ref ⟨.state ([], 0), []⟩)
          (Row.handBackEach (P := P) x other ks) at puts
      obtain ⟨dest, _, rest⟩ := Row.write.inj puts
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨List.mem_cons_self, (Root.binding.inj (congrArg Place.root dest)).1⟩
      obtain ⟨inside, eq⟩ := ih rest tail
      exact ⟨List.mem_cons_of_mem _ inside, eq⟩

end

variable {C P T : Type} [Code C P] {c : C} {r : Realization T P} {env : Env}
  {ms : Nat → Machine P} {t n : Nat} {s : StrandId} {st : Strand P} {fr : Frame P}
  {name : String} {owner : String → ActId} {names : List String} {store now : Store}
  {events : List RowEvent} {a : Access}

theorem HandBackAt.visit (h : HandBackAt c r env ms t n s st fr name owner names store events a now) :
    ∃ key ∈ names, HandBackVisit st.reach fr.act (owner key) key events n a now := by
  obtain ⟨key, mem, u, before, visit⟩ :=
    (visitFrom fr.point .entry h.trace).2 n a (Nat.zero_le _) h.index
  have eq := h.before
  change (Code.rowAt c fr.point fr.act).storeBefore st.reach fr.point (ms t).store n = some now at eq
  rw [h.shape] at eq
  obtain rfl := Option.some.inj (before.symm.trans eq)
  exact ⟨key, mem, visit⟩

/-- Use the owner's path for the actual source row even if the caller
presented the same row with a different function outside its domain. -/
theorem HandBackAt.source (h : HandBackAt c r env ms t n s st fr name owner names store events a now)
    {other : String → ActId} {keys : List String}
    (row : Code.rowAt c fr.point fr.act = Row.handBackEach fr.act other keys)
    (paths : ∀ key ∈ keys, HandBackPath c env ms t (other key) fr.act) :
    ∃ key ∈ names, HandBackVisit st.reach fr.act (owner key) key events n a now ∧
      HandBackPath c env ms t (owner key) fr.act := by
  obtain ⟨key, mem, visit⟩ := h.visit
  obtain ⟨inside, eq⟩ := handBack_owner_eq (h.shape.symm.trans row) key mem
  exact ⟨key, mem, visit, eq.symm ▸ paths key inside⟩

#print axioms HandBackAt.visit
#print axioms HandBackAt.source

end Kernel.CallProof
