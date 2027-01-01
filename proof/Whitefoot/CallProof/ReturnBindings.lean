module

public import Whitefoot.EventReads
public import Whitefoot.CallProof.HandBackVisit
public import Whitefoot.SafetyPremises.Composition
public import Whitefoot.DescribeProof.LoopRows
public import Whitefoot.MemberSteps
public import Whitefoot.TypingStatements

/-!
# Values read and returned by an ordered member

A handback reads the member's own bindings, even when the destination is
another member. A write may target that same activation, but then it
writes back exactly the value just read. Thus all later reads of member
bindings agree with the store at the start of the row.
-/

@[expose] public section


namespace Kernel.DescribeProof.Loop

variable {w : MemberAt} {own : ActId} {ns : List String} {t u : Store}

private theorem afterWrite {n : String} {v : Held} (get : t.get? (Place.binding own n) = some v)
    (dest : ActId) (x : String) :
    (t.setRoot (.binding dest n) (some v)).root? (.binding own x) = t.root? (.binding own x) := by
  by_cases eq : Root.binding own x = .binding dest n
  · obtain ⟨rfl, rfl⟩ := Root.binding.inj eq
    exact (Store.root?_setRoot_self _ _ _).trans get.symm
  exact Store.root?_setRoot_other _ _ eq

/-- The next instruction is either the start of a suffix or the write
of the value just read. In both cases all private roots still agree
with the initial store, including after a write back to oneself. -/
private theorem handBackCut {r : StrandReach} {row : Row SourcePt} {pre : List RowEvent}
    (plain : r.redirect = [])
    (cut : RowPrefix r (Row.handBackEach (P := SourcePt) own (w.owner own) ns) t row u pre) :
    (∀ x, u.root? (.binding own x) = t.root? (.binding own x)) ∧
    ((∃ names, names <:+ ns ∧ row = Row.handBackEach own (w.owner own) names) ∨
      ∃ n names v, (n :: names) <:+ ns ∧ u.get? (Place.binding own n) = some v ∧
        row = .write (Place.binding (w.owner own n) n) v (Row.handBackEach own (w.owner own) names)) := by
  induction cut with
  | entry => exact ⟨fun _ => rfl, .inl ⟨ns, List.suffix_refl _, rfl⟩⟩
  | @step row s acc a added next out _ advance ih =>
    obtain ⟨same, ⟨names, suffix, rfl⟩ | ⟨n, names, v, suffix, read, rfl⟩⟩ := ih
    · cases names with
      | nil => rw [Row.handBackEach] at advance; cases advance
      | cons n names =>
        rw [Row.handBackEach] at advance
        cases advance with
        | read ha _ get =>
          rw [ha, plain] at get
          refine ⟨same, ?_⟩
          rename_i v _
          by_cases gone : departing own v = true
          · exact .inl ⟨names, (List.suffix_cons n names).trans suffix, ite_eq_left gone⟩
          · exact .inr ⟨n, names, v, suffix, get, ite_eq_right gone⟩
    · cases advance with
      | write ha _ put =>
        rw [ha, plain] at put
        change some (s.setRoot (.binding (w.owner own n) n) (some v)) = some out at put
        cases put
        exact ⟨fun x => (afterWrite read _ x).trans (same x),
          .inl ⟨names, (List.suffix_cons n names).trans suffix, rfl⟩⟩

/-- Every listed name was read. The last write for that name, if any,
went to its own outer owner. This also handles repeated names. -/
theorem Handed.result (steps : Handed w own ns t u) (x : String) (mem : x ∈ ns) :
    ∃ v, t.root? (.binding own x) = some v ∧
      u.root? (.binding (w.owner own x) x) =
        if departing own v then t.root? (.binding (w.owner own x) x) else some v := by
  induction steps with
  | done => cases mem
  | @skip n names s last v get leaves tail ih =>
    by_cases later : x ∈ names
    · exact ih later
    obtain rfl := (List.mem_cons.mp mem).resolve_right later
    refine ⟨v, get, ?_⟩
    rw [ite_eq_left leaves]
    exact tail.keeps _ fun y hy eq => later ((Root.binding.inj eq).2.symm ▸ hy)
  | @put n names s last v get stays tail ih =>
    by_cases later : x ∈ names
    · obtain ⟨z, read, endAt⟩ := ih later
      rw [afterWrite get] at read
      refine ⟨z, read, ?_⟩
      rw [endAt]
      by_cases same : x = n
      · subst x
        have eq : some v = some z := get.symm.trans read
        cases eq
        simp only [stays, Bool.false_eq_true, ↓reduceIte]
      · rw [Store.root?_setRoot_other _ _ (fun eq => same (Root.binding.inj eq).2)]
    obtain rfl := (List.mem_cons.mp mem).resolve_right later
    refine ⟨v, get, ?_⟩
    rw [ite_eq_right (Bool.eq_false_iff.mp stays), tail.keeps (.binding (w.owner own x) x) (fun y hy eq => later ((Root.binding.inj eq).2.symm ▸ hy))]
    exact Store.root?_setRoot_self _ _ _

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {b : Body T} {runs : String → Option Bool}

omit [DecidableEq T] in
private theorem kindNamed (g : Root → Root) (k : Option (Kind T)) (v : Held) :
    Kind.admitsAt tc k (v.renamed g) ↔ Kind.admitsAt tc k v := by
  cases k with
  | none => exact Iff.rfl
  | some k => cases k <;> cases v <;> simp [Kind.admitsAt, Kind.admits, Held.renamed, RunBase.keyed]

omit [DecidableEq T] in
/-- The body's tape applies to every actual read, including a read that
skips the write. No successful execution of the row is needed. -/
theorem handBackAnswers {r : StrandReach} (plain : r.redirect = [])
    (typed : ∀ x ∈ ns, ∀ v, t.root? (.binding own x) = some v → Kind.admitsAt tc (bindingKind b runs x) v) :
    RowAnswers tc r (Row.handBackEach (P := SourcePt) own (w.owner own) ns) (ns.map (bindingKind b runs)) t := by
  induction ns generalizing t with
  | nil => exact True.intro
  | cons n names ih =>
    rw [Row.handBackEach, List.map_cons, RowAnswers, plain]
    intro v _ get
    have read : t.get? (Place.binding own n) = some v := get
    refine ⟨typed n List.mem_cons_self v read, ?_⟩
    split
    · exact ih fun x hx => typed x (List.mem_cons_of_mem _ hx)
    · rw [RowAnswers, plain]
      intro next _ put
      change some (t.setRoot (.binding (w.owner own n) n) (some v)) = some next at put
      cases put
      apply ih
      intro x hx z found
      rw [afterWrite read] at found
      exact typed x (List.mem_cons_of_mem _ hx) z found

omit [DecidableEq T] in
/-- Transport the declaration and run classification at the resumed
node through the actual name of each private binding. -/
theorem handBackNamed {r : StrandReach} (plain : r.redirect = []) {m : Machine SourcePt}
    (typed : ∀ x ∈ ns, ∀ v, (m.store.renamed (viewNames m.running)).root?
      (viewNames m.running (.binding own x)) = some v → Kind.admitsAt tc (bindingKind b runs x) v) :
    RowAnswers tc r (Row.handBackEach (P := SourcePt) own (w.owner own) ns) (ns.map (bindingKind b runs)) m.store := by
  apply handBackAnswers plain
  intro x hx v get
  apply (kindNamed (tc := tc) (viewNames m.running) (bindingKind b runs x) v).mp
  apply typed x hx
  rw [Store.root?_renamed (viewNames_injective _), get]
  rfl

/-- The classification of one held value does not depend on its
activation. A copy keeps it, a new binding needs its own selection. -/
def ReturnValue (b : Body T) (runs : String → Option Bool) (x : String) (v : Held) : Prop :=
  (∃ ty, b.decl? x = some (ty, .ref)) ∧ ∃ z, v.sel? = some z ∧ z.run? = runs x

omit [DecidableEq T] in
/-- A successful prefix suffices, even when the rest of the return
never runs. The private value has its original selection before the
departure test, so the result also covers a skipped write. -/
theorem handBackSelection {r : StrandReach} {pre : List RowEvent}
    {x : String} {rest : List String} {v : Held} (plain : r.redirect = [])
    (cut : RowPrefix r (Row.handBackEach (P := SourcePt) own (w.owner own) ns) t
      (Row.handBackEach own (w.owner own) (x :: rest)) u pre)
    (get : u.get? (Place.binding own x) = some v)
    (typed : x ∈ ns → t.root? (.binding own x) = some v → ReturnValue b runs x v) :
    ∃ z, v.sel? = some z ∧ z.run? = runs x := by
  obtain ⟨same, atCut⟩ := handBackCut plain cut
  have initial := (same x).symm.trans get
  refine (typed ?_ initial).2
  rcases atCut with ⟨names, suffix, eq⟩ | ⟨_, _, _, _, _, eq⟩
  · cases names with
    | nil => rw [Row.handBackEach, Row.handBackEach] at eq; cases eq
    | cons y ys =>
      rw [Row.handBackEach, Row.handBackEach] at eq
      have place := (Row.read.inj eq).1
      have name := (Root.binding.inj (congrArg Place.root place)).2
      subst y
      exact suffix.subset List.mem_cons_self
  · rw [Row.handBackEach] at eq
    cases eq

#print axioms handBackSelection

omit [DecidableEq T] in
theorem lengthWord (word : ∀ v, fitsTy tc tc.word v = true ↔ v.isInt 64 false = true) (n : Nat) :
    fitsTy tc tc.word (.int 64 false n) = true ↔ n < 2 ^ 64 := by
  rw [word]
  simp only [Owned.isInt, beq_self_eq_true, Bool.true_and, inRange, Bool.false_eq_true,
    ↓reduceIte, decide_eq_true_eq]
  omega

omit [DecidableEq T] in
theorem ReturnValue.admits {x : String} {v : Held} (value : ReturnValue b runs x v)
    (word : ∀ h, fitsTy tc tc.word h = true ↔ h.isInt 64 false = true)
    (count : v.counted) : Kind.admitsAt tc (bindingKind b runs x) v := by
  obtain ⟨⟨ty, decl⟩, z, sel, table⟩ := value
  cases v with
  | owned _ => cases sel
  | ref p ks =>
    obtain rfl := Option.some.inj sel
    rw [bindingKind, decl, ← table]
    exact True.intro
  | range base es ks =>
    obtain rfl := Option.some.inj sel
    rw [bindingKind, decl, ← table]
    exact ⟨rfl, (lengthWord word es.length).mpr count⟩

omit [DecidableEq T] in
/-- Only the names actually handed back need classifications. All
lengths are bounded in the reachable store at the start of this row. -/
theorem Handed.typedReads {r : StrandReach} (h : Handed w own ns t u)
    (plain : r.redirect = [])
    (word : ∀ v, fitsTy tc tc.word v = true ↔ v.isInt 64 false = true)
    (values : ∀ x ∈ ns, ∀ v, t.root? (.binding own x) = some v → ReturnValue b runs x v)
    (counts : ∀ p v, t.get? p = some v → v.counted) :
    RowAnswers tc r (Row.handBackEach (P := SourcePt) own (w.owner own) ns) (ns.map (bindingKind b runs)) t ∧
      ∀ x ∈ ns, ∃ v, t.root? (.binding own x) = some v ∧ Kind.admitsAt tc (bindingKind b runs x) v ∧
        u.root? (.binding (w.owner own x) x) =
          if departing own v then t.root? (.binding (w.owner own x) x) else some v := by
  have typed : ∀ x ∈ ns, ∀ v, t.root? (.binding own x) = some v → Kind.admitsAt tc (bindingKind b runs x) v := by
    intro x hx v get
    exact (values x hx v get).admits word (counts (Place.binding own x) v get)
  refine ⟨handBackAnswers plain typed, ?_⟩
  intro x hx
  obtain ⟨v, get, final⟩ := h.result x hx
  exact ⟨v, get, typed x hx v get, final⟩

/-- Keep the actual machine and the witness that supplies the tape.
The owner of a destination can be an enclosing member. -/
theorem Handed.readsAt {R : Reader} {wit : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {r : StrandReach}
    {fn : Nat} {body : Body R.BodyTy}
    (h : Handed w own ns m.store u) (plain : r.redirect = [])
    (chapters : ChapterPremises wit src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (values : ∀ x ∈ ns, ∀ v, m.store.root? (.binding own x) = some v →
      ReturnValue body (wit.types.runs fn) x v) :
    (∀ x ∈ ns, ∃ ty, body.decl? x = some (ty, .ref)) ∧
      RowAnswers (R.cells src) r (Row.handBackEach (P := SourcePt) own (w.owner own) ns)
        (ns.map (bindingKind body (wit.types.runs fn))) m.store := by
  refine ⟨?_, (h.typedReads plain chapters.rows.typed.sound.word values
    (chapters.ownership.counted free m reach)).1⟩
  intro x hx
  obtain ⟨v, get, _⟩ := h.result x hx
  exact (values x hx v get).1

#print axioms Handed.readsAt
#print axioms ReturnValue.admits
#print axioms Handed.typedReads
#print axioms Handed.result
#print axioms handBackAnswers
#print axioms handBackNamed

end Kernel.DescribeProof.Loop

namespace Kernel.CallProof

/-- Only the identity and outer paths come from the member history. -/
def ReturnOwners {T : Type} (c : Started SiteCode) (r : Realization T SourcePt)
    (env : Env) (ms : Nat → Machine SourcePt) (t : Nat) : Prop :=
  ∀ s st fr name owner names store events n a now,
      HandBackAt c r env ms t n s st fr name owner names store events a now →
      ∃ w : MemberAt, fr.point.caller = some (.member w) ∧ c.code.hasMember w = true ∧
        fr.point.phase = memberReturnPhase ∧
        ∀ key ∈ w.bound, (Place.binding fr.act key).outsideCopies = true →
          ∀ d, w.outer.lookup key = some d → HandBackPath c env ms t d fr.act

/-- The source reading supplies the actual member and the launch path
of each receiving binding. The execution determines which access of
which name occurred, including reads that led to a skipped write. -/
theorem HandBackSources.of_members {T : Type} {c : Started SiteCode}
    {r : Realization T SourcePt} {env : Env} {ms : Nat → Machine SourcePt} {t : Nat}
    (members : ReturnOwners c r env ms t) :
    HandBackSources c r env ms t := by
  intro s st fr name owner names store events n a now cut
  obtain ⟨w, role, placed, phase, paths⟩ :=
    members s st fr name owner names store events n a now cut
  apply cut.source (other := w.owner fr.act)
    (keys := w.bound.filter fun key => (Place.binding fr.act key).outsideCopies)
    (DescribeProof.Loop.returnRow role placed phase fr.act)
  intro key mem
  obtain ⟨bound, outside⟩ := List.mem_filter.mp mem
  unfold MemberAt.owner
  cases dest : w.outer.lookup key with
  | none => exact .self
  | some d => exact paths key bound outside d dest

#print axioms HandBackSources.of_members

end Kernel.CallProof
