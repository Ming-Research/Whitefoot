module

public import Whitefoot.ConcurrencyProof.CleanupReached
public import Whitefoot.ConcurrencyProof.Guards
public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.Unrecorded
public import Whitefoot.ConcurrencyProof.StepConditions
public import Whitefoot.ConcurrencyProof.ChildQueue

/-!
# A step beside the cleanups the strands owe

A step that is no cleanup of a frozen or one-word object leaves every such
cleanup in its queue (`stays`) and queues no release of such an object's root
(`brings`). Its events are not read as a cleanup's, whatever its strand did
before (`plain`): the first of them neither frees nor ends a handle nor
consumes such a root, and none ends such an object's life.
-/

@[expose] public section


namespace Kernel
namespace StepQueue

open CleanupOrder CleanupReached

variable {C P : Type} {a m n u : Machine P}

/-! ## The events of a step -/

/-- An event that belongs to no cleanup begun before it. -/
def Opens : EvKind → Prop
  | .free _ | .handleEnd _ => False
  | .access x => x.kind = .consume → ∀ o, ¬ IsRoot x.place.root o
  | _ => True

/-- An event that neither belongs to a cleanup begun before it nor begins
one. -/
def Fine (k : EvKind) : Prop := Opens k ∧ k.endsLife = false

theorem opens_clear {k : EvKind} (h : Opens k) : Opens k.clear := by cases k <;> exact h

/-- Any of a list of events made has a kind that belongs to no cleanup before
it, where each kind is so. -/
theorem opens_made {ks : List EvKind} (h : ∀ k ∈ ks, Opens k) (s g : StrandId) {e : Event}
    (he : (unrecorded (ks.map (event s g))).head? = some e) : Opens e.kind := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_head? he)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
  exact opens_clear (h k hk)

/-- The first event of two lists, their window records left out, is the
first's where it has one. -/
theorem head_old {es es' : List Event} (some_ : unrecorded es ≠ []) :
    (unrecorded (es ++ es')).head? = (unrecorded es).head? := by
  rw [unrecorded_append]
  cases h : unrecorded es with
  | nil => exact absurd h some_
  | cons => rfl

/-- Machine `m` adds to the events `l` some that end no life, none the host's.
The first of them, the window records left out, belongs to no cleanup before
it, and there is one, where `begun` holds. -/
structure Since (begun : Prop) (l : Array Event) (m : Machine P) : Prop where
  record : m.record = true
  events : ∃ es, m.trace.toList = l.toList ++ es ∧ (begun → unrecorded es ≠ []) ∧
    (∀ e, (unrecorded es).head? = some e → Opens e.kind) ∧ ∀ e ∈ es, e.kind.endsLife = false ∧ e.byHost = false

/-- The events a step adds to `a` are no cleanup's, and all or none of them are
the host's. -/
def Plain (a n : Machine P) : Prop :=
  ∃ es, n.trace.toList = a.trace.toList ++ es ∧ (∀ e, (unrecorded es).head? = some e → Opens e.kind) ∧
    (∀ e ∈ es, ∀ o b, e.kind = .endOfLife o b → ∃ ob, a.obj? o = some ob ∧ ob.kind = .shared) ∧
    ∃ b, ∀ e ∈ es, e.byHost = b

theorem refused {x : Access} {o : ObjId} (root : IsRoot x.place.root o) (kind : x.kind = .consume)
    (hs : List ObjId) : x.admitted hs = false := by
  rcases root with r | r <;> simp [Access.admitted, r, kind]

theorem fine_one {k : EvKind} (h : Fine k) : ∀ x ∈ [k], Fine x := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact h

theorem fine_write (p q : Place) (v : Held) : ∀ k ∈ EvKind.ofWrite { kind := .write, place := p } q v, Fine k := by
  intro k hk
  unfold EvKind.ofWrite RowEvent.ofWrite at hk
  have write : Fine (.access { kind := .write, place := p }) := ⟨fun e => (nomatch e), rfl⟩
  split at hk
  · rcases List.mem_cons.mp hk with rfl | hk
    · exact write
    · rw [List.mem_singleton.mp hk]
      exact ⟨True.intro, rfl⟩
  · rw [List.mem_singleton.mp hk]
    exact write

theorem fine_quiet {ks : List EvKind} (touch : ∀ k ∈ ks, k.touchesObject = false)
    (still : ∀ k ∈ ks, k.writes = false) : ∀ k ∈ ks, Fine k := by
  intro k hk
  have t := touch k hk
  have w := still k hk
  cases k with
  | access x =>
    refine ⟨fun e => ?_, rfl⟩
    simp [EvKind.writes, Access.writes, e] at w
  | share | atomicBegin | handleEnd | endOfLife => cases t
  | free => cases w
  | _ => exact ⟨True.intro, rfl⟩

theorem fine_exit (m : Machine P) (act : ActId) : ∀ k ∈ activationEnd m act, Fine k :=
  fine_quiet (StepWalk.fixedExit _ _) (StepWalk.stillExit _ _)

theorem fine_args (act : ActId) (args : List (String × Held)) : ∀ k ∈ bindEvents act args, Fine k :=
  fine_quiet (StepWalk.fixedArgs _ _) (StepWalk.stillArgs _ _)

theorem fine_start (child : StrandId) (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ EvKind.start child :: bindEvents act args, Fine k := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨True.intro, rfl⟩
  · exact fine_args act args k hk

/-- No row consumes a frozen or one-word object's root. -/
theorem fine_stamp {w : WindowStamp} {es : List RowEvent}
    (h : ∀ k ∈ es.map RowEvent.toEvKind, Fine k) : ∀ k ∈ w.kinds es, Fine k := by
  intro k hk
  rcases List.mem_append.mp hk with h₁ | h₂
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h₁
    have fine := h _ (List.mem_map_of_mem he)
    cases e <;> exact ⟨fine.1, rfl⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₂
    exact ⟨trivial, rfl⟩

theorem fine_row {r : StrandReach} {code : Row P} {s t : Store} {evs : List RowEvent} {ctl : Control P}
    (ok : execRow r code s [] = .ok t evs ctl) : ∀ k ∈ evs.map RowEvent.toEvKind, Fine k := by
  have all : ∀ e ∈ evs, Fine e.toEvKind := by
    refine execRow_induction r code s t evs ctl ok (fun _ acc => ∀ e ∈ acc, Fine e.toEvKind)
      (fun _ he => (nomatch he)) ?_
    intro row s acc x added next t _ adv _ old e he
    rcases List.mem_append.mp he with he | he
    · exact old e he
    · cases adv with
      | read ha _ _ =>
        subst ha
        rw [List.mem_singleton.mp he]
        exact ⟨fun e => (nomatch e), rfl⟩
      | consume ha hd _ _ =>
        subst ha
        rw [List.mem_singleton.mp he]
        refine ⟨fun kind o root => ?_, rfl⟩
        simp only [Access.defined, Bool.and_eq_true] at hd
        rw [refused root kind] at hd
        cases hd.2
      | write ha _ _ =>
        subst ha
        exact fine_write _ _ _ _ (List.mem_map_of_mem he)
      | claim ha _ _ _ _ =>
        subst ha
        rw [List.mem_singleton.mp he]
        exact ⟨fun e => (nomatch e), rfl⟩
  intro k hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  exact all e he

namespace Since

variable {b : Prop} {l : Array Event} {y : StrandId} {ks : List EvKind} {hs : List ObjId}

theorem refl (rec : m.record = true) : Since False m.trace m :=
  ⟨rec, [], (List.append_nil _).symm, fun h => h.elim, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

theorem same (h : Since b l m) (tr : n.trace = m.trace) (rec : n.record = m.record) : Since b l n :=
  ⟨rec.trans h.record, by rw [tr]; exact h.events⟩

theorem weak (h : Since True l m) : Since b l m := by
  obtain ⟨es, tr, some_, rest⟩ := h.events
  exact ⟨h.record, es, tr, fun _ => some_ True.intro, rest⟩

theorem store (h : Since b l m) (t : Store) : Since b l { m with store := t } := h.same rfl rfl

theorem setObj (h : Since b l m) (o : ObjId) (ob : Obj) : Since b l (m.setObj o ob) := h.same rfl rfl

theorem setCounts (h : Since b l m) (o : StrandId) (k : Counts) : Since b l (m.setCounts o k) := h.same rfl rfl

theorem setStrand (h : Since b l m) (st : Strand P) : Since b l (m.setStrand st) := h.same rfl rfl

theorem claims (h : Since b l m) (xs : List Access) : Since b l (m.noteClaims xs) :=
  h.same (PlaceFrame.trace_note _ _) (Machine.noteClaims_record _ _)

theorem emit (h : Since b l m) (y : StrandId) (fine : ∀ k ∈ ks, Fine k) : Since b l (m.emit y ks) := by
  obtain ⟨es, tr, some_, head, quiet⟩ := h.events
  refine ⟨(Guards.Log.emit_record _ _ _).trans h.record, es ++ ks.map (event y (m.originOf y)), ?_, ?_, ?_, ?_⟩
  · exact (ChildEvents.emit_trace _ _ _ h.record).trans ((congrArg (· ++ _) tr).trans (List.append_assoc _ _ _))
  · rw [unrecorded_append]
    exact fun hb none => some_ hb (List.append_eq_nil_iff.mp none).1
  · intro e he
    by_cases none_ : unrecorded es = []
    · rw [unrecorded_append, none_, List.nil_append] at he
      exact opens_made (fun k hk => (fine k hk).1) _ _ he
    · rw [head_old none_] at he
      exact head e he
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact quiet e he
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      exact ⟨(fine k hk).2, rfl⟩

/-- After an event of the step any that ends no life may come. -/
theorem later (h : Since True l m) (y : StrandId) (quiet : ∀ k ∈ ks, k.endsLife = false) :
    Since True l (m.emit y ks) := by
  obtain ⟨es, tr, some_, head, old⟩ := h.events
  refine ⟨(Guards.Log.emit_record _ _ _).trans h.record, es ++ ks.map (event y (m.originOf y)), ?_, ?_, ?_, ?_⟩
  · exact (ChildEvents.emit_trace _ _ _ h.record).trans ((congrArg (· ++ _) tr).trans (List.append_assoc _ _ _))
  · rw [unrecorded_append]
    exact fun hb none => some_ hb (List.append_eq_nil_iff.mp none).1
  · intro e he
    rw [head_old (some_ True.intro)] at he
    exact head e he
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact old e he
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      exact ⟨quiet k hk, rfl⟩

theorem first (h : Since b l m) (y : StrandId) (real : ∃ k ∈ ks, k.records = false) (fine : ∀ k ∈ ks, Fine k) :
    Since True l (m.emit y ks) := by
  obtain ⟨es, tr, _, head, quiet⟩ := (h.emit y fine).events
  refine ⟨(Guards.Log.emit_record _ _ _).trans h.record, es, tr, fun _ none => ?_, head, quiet⟩
  obtain ⟨es', tr', _⟩ := h.events
  rw [ChildEvents.emit_trace _ _ _ h.record, tr', List.append_assoc] at tr
  obtain ⟨k, hk, no⟩ := real
  have mem : event y (m.originOf y) k ∈ es := by
    rw [← List.append_cancel_left tr]
    exact List.mem_append_right _ (List.mem_map_of_mem hk)
  have there : (event y (m.originOf y) k).clear ∈ unrecorded es :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, by rw [show (event y (m.originOf y) k).kind = k from rfl, no]; rfl⟩)
  rw [none] at there
  cases there

theorem write (h : Since b l m) {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok n) : Since b l n := by
  unfold lifecycleWrite at ok
  dsimp only at ok
  split at ok <;> cases ok
  exact (h.store _).emit _ (fine_write _ _ _)

theorem writes (h : Since b l m) {ws : List (Place × Held)} (ok : writePairs m y hs ws = .ok n) : Since b l n := by
  induction ws generalizing m with
  | nil =>
    rw [writePairs] at ok
    cases ok
    exact h
  | cons w ws ih =>
    obtain ⟨p, v⟩ := w
    rw [writePairs] at ok
    split at ok
    · next u e => exact ih (h.write e) ok
    · contradiction

theorem create (h : Since b l m) {o : ObjId} {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned}
    {dest : Place} (ok : Kernel.create m y hs o kind walk value dest = .ok n) : Since b l n := by
  unfold Kernel.create at ok
  dsimp only at ok
  refine Since.write (Since.emit (h.same ?_ ?_) _ ?_) ok
  · rfl
  · rfl
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨True.intro, rfl⟩
    · rw [List.mem_singleton.mp hk]
      exact ⟨fun e => (nomatch e), rfl⟩

theorem share (h : Since b l m) {o : ObjId} {dest : Place} (ok : Kernel.share m y hs o dest = .ok n) :
    Since b l n := by
  unfold Kernel.share at ok
  split at ok
  · split at ok
    · exact ((h.setObj _ _).emit _ (fine_one (k := .share o) ⟨True.intro, rfl⟩)).write ok
    · contradiction
  · contradiction

theorem begins (h : Since b l m) {o : ObjId} (ok : beginStatement m y o = .ok n) : Since b l n := by
  unfold beginStatement at ok
  split at ok
  · split at ok
    · cases ok
      exact (h.setObj _ _).emit _ (fine_one (k := .atomicBegin o) ⟨True.intro, rfl⟩)
    · contradiction
  · contradiction

theorem endHandle (h : Since True l m) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : Kernel.endHandle m y o r = .ok (n, ps)) : Since True l n := by
  have quiet : ∀ k ∈ [EvKind.handleEnd o], k.endsLife = false := by
    intro k hk
    rw [List.mem_singleton.mp hk]
    rfl
  unfold Kernel.endHandle at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · dsimp only at ok
      split at ok <;> cases ok <;> exact (h.setObj _ _).later _ quiet

theorem endHandles (h : Since True l m) {os : List ObjId} {ps : List Pending}
    (ok : Kernel.endHandles m y os = .ok (n, ps)) : Since True l n := by
  induction os generalizing m ps with
  | nil =>
    simp only [Kernel.endHandles, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, _⟩ := ok
    exact h
  | cons o os ih =>
    rw [Kernel.endHandles] at ok
    split at ok
    · contradiction
    · next first =>
      split at ok
      · contradiction
      · next rest =>
        cases ok
        exact ih (h.endHandle first) rest

theorem complete : ∀ {os : List ObjId} {b : Prop} {m n : Machine P} {ps : List Pending}, Since b l m →
    completeStatement m y os = .ok (n, ps) → Since b l n
  | [], b, m, n, ps, h, ok => by
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, _⟩ := ok
    exact h
  | o :: os, b, m, n, ps, h, ok => by
    rw [completeStatement] at ok
    split at ok
    · contradiction
    · next one =>
      split at ok
      · contradiction
      · next rest =>
        cases ok
        have begun := h.first y ⟨_, List.mem_cons_self, rfl⟩ (fine_one (k := .atomicEnd o) ⟨True.intro, rfl⟩)
        exact (complete (begun.endHandle one) rest).weak

theorem close (h : Since b l m) {p d : Place} {ps : List Pending}
    (ok : Kernel.close m y hs p d = .ok (n, ps)) : Since b l n := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i defined _ _ _
    refine (((h.store _).first y ⟨_, List.mem_cons_self, rfl⟩ ?_).endHandle ok).weak
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · refine ⟨fun kind o root => ?_, rfl⟩
      simp only [Access.defined, Bool.and_eq_true] at defined
      rw [refused root kind] at defined
      cases defined.2
    · rw [List.mem_singleton.mp hk]
      exact ⟨True.intro, rfl⟩
  all_goals contradiction

theorem release (h : Since b l m) {walk : Owned → List ObjId} {p : Place} {ps : List Pending}
    (other : ∀ o, ¬ IsRoot p.root o) (ok : Kernel.release walk m y p = .ok (n, ps)) : Since b l n := by
  unfold Kernel.release at ok
  split at ok
  · next value store _ _ =>
    have one : Since True l (({ m with store } : Machine P).emit y [.access { kind := .consume, place := p }]) :=
      (h.store store).first y ⟨_, List.mem_cons_self, rfl⟩ (fine_one ⟨fun _ => other, rfl⟩)
    cases value with
    | ref => cases ok; exact one.weak
    | range => cases ok; exact one.weak
    | owned v =>
      refine (Since.endHandles ?_ ok).weak
      split
      · exact one
      · refine one.later _ fun k hk => ?_
        rw [List.mem_singleton.mp hk]
        rfl
  · contradiction

theorem reduce (h : Since b l m) {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell m y r acts cl = .ok n) : Since b l n := by
  have read : ∀ p : Place, Fine (.access { kind := .read, place := p }) := fun p => ⟨fun e => (nomatch e), rfl⟩
  have reads : ∀ k ∈ acts.map fun x => EvKind.access { kind := .read, place := cl.copy x }, Fine k := by
    intro k hk
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
    exact read _
  unfold reduceCell at ok
  dsimp only at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    refine (h.emit _ fun k hk => ?_).write ok
    rcases List.mem_cons.mp hk with rfl | hk
    · exact read _
    · exact reads k hk
  · split at ok
    · exact (h.emit _ reads).write ok
    · cases ok
      exact h.emit _ reads

theorem reduces (h : Since b l m) {r : StrandReach} {acts : List ActId} {cells : List Cell} {i : Nat}
    (ok : reduceCells m y r acts i cells = .ok n) : Since b l n :=
  reduceCells_keeps (R := Since b l) ok
    (fun ks reads => h.emit _ fun k hk => by
      obtain ⟨_, _, _, rfl⟩ := reads k hk
      exact ⟨fun e => (nomatch e), rfl⟩)
    (fun _ _ _ _ g first => g.reduce first)

theorem results (h : Since b l m) {r : StrandReach} {ids : List StrandId}
    (ok : joinResults m y r ids = .ok n) : Since b l n := by
  induction ids generalizing m with
  | nil =>
    rw [joinResults] at ok
    cases ok
    exact h
  | cons i ids ih =>
    rw [joinResults] at ok
    split at ok
    · split at ok
      · split at ok
        · next first => exact ih (h.write first) ok
        · contradiction
      · contradiction
      · exact ih h ok
    · exact ih h ok

theorem launch (o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat), Since b l m →
      Since b l (startMembers m y o site cells r i entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [startMembers_cons]
    refine launch o site cells r rest _ _ ?_
    exact Since.emit (h.same (n := startBase m y o site cells r i entry args) rfl rfl) _ (fine_start _ _ _)

theorem inOrder (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat), Since b l m →
      Since b l (inOrderMembers m o site i entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [inOrderMembers_cons]
    exact inOrder o site rest _ _ (h.same (n := inOrderNext m o site i args) rfl rfl)

theorem plain (h : Since b a.trace n) : Plain a n := by
  obtain ⟨es, tr, _, head, quiet⟩ := h.events
  refine ⟨es, tr, head, fun e he o r kind => ?_, false, fun e he => (quiet e he).2⟩
  have no := (quiet e he).1
  rw [kind] at no
  cases no

/-- The events of the host's step. -/
theorem mark (h : Since b a.trace m) : Plain a (m.markHost a.trace.size) := by
  obtain ⟨es, tr, _, head, quiet⟩ := h.events
  refine ⟨_, Machine.markHost_append tr, ?_, ?_, true, ?_⟩
  · intro e he
    rw [unrecorded_mark, List.head?_map] at he
    obtain ⟨e', first, rfl⟩ := Option.map_eq_some_iff.mp he
    exact head e' first
  · intro e he o r kind
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    have no := (quiet e' he').1
    have kind : e'.kind = .endOfLife o r := kind
    rw [kind] at no
    cases no
  · intro e he
    obtain ⟨e', _, rfl⟩ := List.mem_map.mp he
    rfl

end Since

/-- The end of a shared object's life. -/
theorem life_plain {y : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending} (rec : m.record = true)
    (shared : m.unshared o = false) (ok : endOfLife m y o r = .ok (n, ps)) : Plain m n := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob look
  split at ok <;> try contradiction
  have root : ∀ i, ¬ IsRoot (ob.kind.root o) i := by
    intro i root
    have k := (isRoot_kind root).2
    simp [Machine.unshared, look, k] at shared
  have one := ChildEvents.emit_trace (m.setObj o { ob with live := false }) y [.endOfLife o r.isSome] rec
  have recM := (Guards.Log.emit_record (m.setObj o { ob with live := false }) y [.endOfLife o r.isSome]).trans
    (show (m.setObj o { ob with live := false }).record = true from rec)
  generalize (m.setObj o { ob with live := false }).emit y [.endOfLife o r.isSome] = M at ok one recM
  generalize (m.setObj o { ob with live := false }).originOf y = g at one
  have one : M.trace.toList = m.trace.toList ++ [event y g (.endOfLife o r.isSome)] := one
  have kindO : ob.kind = .shared := by simpa [Machine.unshared, look] using shared
  have end_ : ∀ i b, (event y g (.endOfLife o r.isSome)).kind = .endOfLife i b →
      ∃ ob, m.obj? i = some ob ∧ ob.kind = .shared := by
    intro i b kind
    cases kind
    exact ⟨ob, look, kindO⟩
  cases r with
  | none =>
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    refine ⟨_, one, fun e he => ?_, fun e he i b kind => ?_, false, fun e he => ?_⟩
    · have he : some (event y g (.endOfLife o false)) = some e := he
      cases he
      exact True.intro
    · rw [List.mem_singleton.mp he] at kind
      exact end_ i b kind
    · rw [List.mem_singleton.mp he]
      rfl
  | some d =>
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i t _
    cases ok
    have two := ChildEvents.emit_trace { M with store := t } y
      [.access { kind := .consume, place := ⟨ob.kind.root o, []⟩ }, .access { kind := .write, place := d }] recM
    generalize ({ M with store := t } : Machine P).originOf y = g' at two
    refine ⟨_, two.trans ((congrArg (· ++ _) one).trans (List.append_assoc _ _ _)), fun e he => ?_,
      fun e he i b kind => ?_, false, fun e he => ?_⟩
    · have he : some (event y g (.endOfLife o true)) = some e := he
      cases he
      exact True.intro
    · rcases List.mem_append.mp he with he | he
      · rw [List.mem_singleton.mp he] at kind
        exact end_ i b kind
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
        rcases List.mem_cons.mp hk with rfl | hk
        · cases kind
        · rw [List.mem_singleton.mp hk] at kind
          cases kind
    · rcases List.mem_append.mp he with he | he
      · rw [List.mem_singleton.mp he]
        rfl
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
        rfl

/-- What the step of a strand whose next owed step is no cleanup leaves. -/
def Left (s : StrandId) (a n : Machine P) : Prop :=
  OtherStep.Inv a → (∀ x p rest, a.strand? s = some x → x.pending = p :: rest → a.cleanupEntry p = false) →
    Plain a n

/-- A release that is no cleanup is of no frozen or one-word object's root. -/
theorem release_other (inv : OtherStep.Inv a) {x : Strand P} (hx : x ∈ a.strands) {q : Place}
    {w : Owned → List ObjId} (mem : Pending.release q w ∈ x.pending)
    (other : a.cleanupEntry (.release q w) = false) : ∀ o, ¬ IsRoot q.root o := by
  intro o root
  rcases inv.owes x hx _ mem with ⟨i, ob, hob, dead, zero, rfl⟩ | ⟨_, adm⟩
  · have kind := (isRoot_kind root).2
    have clean := ReplayCleanup.cleanup_clean hob dead zero
    simp [Machine.cleanupEntry, clean, Machine.unshared, hob, kind] at other
  · rw [refused root rfl] at adm
    cases adm

theorem walk [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (fun a (m : Machine P) => Since False a.trace m) (Left s) where
  pending := by
    intro a n x st p es h look ok _ owes _ _ _ _ inv head
    have other := head x p _ look owes
    have hx : x ∈ a.strands := List.mem_of_find?_eq_some look
    cases p with
    | release q w =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i made
      cases ok
      refine Since.plain (b := False) ((h.release ?_ made).setStrand _)
      exact release_other inv hx (by rw [owes]; exact List.mem_cons_self) other
    | endOfLife o r =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i made
      cases ok
      have ended := life_plain h.record other made
      exact ended
    | drop act =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      cases ok
      exact Since.plain (b := False) ((h.emit _ (fine_exit _ _)).same rfl rfl)
  row := fun h ok _ => ((h.store _).emit _ (fine_stamp (fine_row ok))).claims _
  set := fun h _ _ _ _ _ _ _ _ _ _ => (h.setStrand _).plain
  emit := fun h touch still => h.emit _ (fine_quiet touch still)
  ended := fun h => h.same rfl rfl
  drop := fun h _ _ => h.same rfl rfl
  write := fun h ok _ => h.write ok
  counts := fun h _ _ _ _ => h.setCounts _ _
  call := fun h _ _ => ((h.store _).emit _ (fine_args _ _)).setCounts _ _
  start := by
    intro a m y o entry args dest w h _ _ _
    refine Since.emit (h.same ?_ ?_) _ (fine_start _ _ _) <;> rfl
  launch := fun h _ _ => Since.launch _ _ _ _ _ _ _ h
  inOrder := fun h _ _ => Since.inOrder _ _ _ _ _ h
  create := fun h _ ok _ _ _ => (h.create ok).setCounts _ _
  share := fun h ok _ _ => h.share ok
  close := fun h ok _ _ _ _ _ _ _ _ _ _ _ _ => ((h.close ok).setStrand _).plain
  begin := fun h ok _ => h.begins ok
  complete := fun h ok _ _ _ _ _ _ _ _ _ _ => ((h.complete ok).setStrand _).plain
  reduce := fun h ok _ => h.reduces ok
  results := fun h ok _ => h.results ok
  commit := fun h inv head => h inv head
  note := fun h => h.same rfl rfl
  finish := fun h _ _ => h.plain

/-! ## What a step is taken from -/

theorem strand_shape [Code C P] {c : C} {env : Env} {s : StrandId} (step : stepAt c env a (.strand s) = some n) :
    ∃ x u eff, a.strand? s = some x ∧ x.completed = false ∧ a.ended = none ∧ a.exhausted env = false ∧
      stepStrand c env a s = .next u eff ∧ n = commit u eff := by
  obtain ⟨u, eff, raw⟩ := stepBy_next step
  obtain ⟨going, ⟨x, here, live⟩, room⟩ := stepStrand_next_shape raw
  refine ⟨x, u, eff, here, live, going, room, raw, ?_⟩
  simp only [stepAt, stepBy, raw] at step
  split at step
  · cases step
    rfl
  · cases step

theorem host_shape [Code C P] {c : C} {env : Env} {s : StrandId} (step : stepAt c env a (.host s) = some n) :
    ∃ x md u k v ws hs qs, a.strand? s = some x ∧
      writePairs (a.emit s [.hostProduce k v ws]) s hs qs = .ok u ∧
      n.strands = (a.setStrand { x with mode := md }).strands ∧ n.trace = (u.markHost a.trace.size).trace ∧
      ∃ k d writes next v, x.mode = .host k d writes next v := by
  simp only [stepAt] at step
  split at step <;> try contradiction
  unfold produceStep at step
  split at step <;> try contradiction
  rename_i x here
  split at step <;> try contradiction
  rename_i k dest writes next mode
  split at step <;> try contradiction
  dsimp only at step
  split at step <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok u =>
    change (Except.ok (u.markHost a.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases step
    have strands : u.strands = a.strands := by rw [writePairs_strands hpairs, Machine.emit_strands]
    refine ⟨x, .host k dest writes next (some (env.inputs.hostOutcome x.origin k)), u, _, _, _, _, _, here, hpairs,
      ?_, rfl, _, _, _, _, _, mode⟩
    show u.strands.map _ = a.strands.map _
    rw [strands]

theorem next_other {x : Strand P} {s : StrandId} {p : Pending} {rest : List Pending} (here : a.strand? s = some x)
    (live : x.completed = false) (head : a.sourceCleans (.strand s) = false) (owes : x.pending = p :: rest) :
    a.cleanupEntry p = false := by
  simpa [Machine.sourceCleans, Machine.cleansNext, here, live, owes] using head

/-- The events of a step that is no cleanup are no cleanup's. -/
theorem plain [Code C P] {c : C} {env : Env} {src : StepSource} (step : stepAt c env a src = some n)
    (rec : a.record = true) (inv : OtherStep.Inv a) (open_ : src ≠ .terminate)
    (head : a.sourceCleans src = false) : Plain a n := by
  cases src with
  | terminate => exact absurd rfl open_
  | strand s =>
    refine (walk c env s).step (Since.refl rec) step inv fun x p rest here owes => ?_
    obtain ⟨x', _, _, here', live, _⟩ := strand_shape step
    obtain rfl := Option.some.inj (here.symm.trans here')
    exact next_other here live head owes
  | host s =>
    obtain ⟨x, md, u, k, v, ws, hs, qs, _, writes, _, tr, _⟩ := host_shape step
    have made := ((Since.refl rec).emit s (fine_one (k := .hostProduce k v ws) ⟨True.intro, rfl⟩)).writes writes
    obtain ⟨es, tr', rest⟩ := made.mark
    exact ⟨es, by rw [tr]; exact tr', rest⟩

/-! ## The queues after a step -/

theorem life_rootless {y : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (shared : m.unshared o = false) (ok : endOfLife m y o r = .ok (n, ps)) : Rootless ps := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob look
  split at ok <;> try contradiction
  cases r with
  | none =>
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    intro p w i mem root
    cases List.mem_singleton.mp mem
    have k := (isRoot_kind root).2
    simp [Machine.unshared, look, k] at shared
  | some d =>
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact rootless_nil

/-- An owed step that is no cleanup puts what it brings before the rest of its
queue, no release of a frozen or one-word object's root among it. -/
theorem owed_queue {x st : Strand P} {p : Pending} {es : List Effect} (other : a.cleanupEntry p = false)
    (hx : x ∈ a.strands) (id : x.id = st.id) (ok : pendingStep a st p = .next u es) :
    ∃ (X : Strand P) (ps : List Pending), X.id = st.id ∧ X.pending = ps ++ st.pending ∧ Rootless ps ∧
      X ∈ u.strands ∧ ∀ t ∈ u.strands, t = X ∨ (t ∈ a.strands ∧ t.id ≠ st.id) := by
  have done : ∀ (m : Machine P) (X : Strand P), m.strands = a.strands → X.id = st.id →
      X ∈ (m.setStrand X).strands ∧ ∀ t ∈ (m.setStrand X).strands, t = X ∨ (t ∈ a.strands ∧ t.id ≠ st.id) := by
    intro m X strands idX
    refine ⟨OwedEnds.self_setStrand (x := x) (by rw [strands]; exact hx) (id.trans idX.symm), fun t ht => ?_⟩
    rcases mem_set ht with e | ⟨ht, ne⟩
    · exact .inl e
    · exact .inr ⟨by rw [← strands]; exact ht, by rw [← idX]; exact ne⟩
  cases p with
  | release q w =>
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    rename_i m' ps made
    cases ok
    refine ⟨{ st with pending := ps ++ st.pending }, ps, rfl, rfl, ends_rootless ?_,
      done m' _ (release_strands made) rfl⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, E, _⟩ := ReplayOwed.released made
    intro q' hq
    obtain ⟨y, _, eq⟩ := E.queued q' hq
    exact ⟨_, _, eq⟩
  | endOfLife o r =>
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    rename_i m' ps made
    cases ok
    exact ⟨{ st with pending := ps ++ st.pending }, ps, rfl, rfl, life_rootless other made,
      done m' _ (endOfLife_strands made) rfl⟩
  | drop act =>
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    cases ok
    refine ⟨{ st with completed := st.completed || (st.frames.isEmpty && st.pending.isEmpty) }, [], rfl, rfl,
      rootless_nil, done _ _ ?_ rfl⟩
    rw [Machine.dropActivation_strands, Machine.emit_strands]

/-- The queue of the strand a step is of, where the step is no cleanup. -/
theorem stepped_queue [Code C P] {c : C} {env : Env} {s : StrandId} (step : stepAt c env a (.strand s) = some n)
    (head : a.sourceCleans (.strand s) = false) {x : Strand P} (here : a.strand? s = some x) {p : Pending}
    {rest : List Pending} (owes : x.pending = p :: rest) :
    ∃ (X : Strand P) (ps : List Pending), X.id = s ∧ X.pending = ps ++ rest ∧ Rootless ps ∧
      X ∈ n.strands ∧ ∀ t ∈ n.strands, t = X ∨ (t ∈ a.strands ∧ t.id ≠ s) := by
  obtain ⟨x', u, eff, here', live, going, room, raw, rfl⟩ := strand_shape step
  obtain rfl := Option.some.inj (here.symm.trans here')
  have id : x.id = s := StepWalk.found_id here
  rw [stepStrand_pending going here live room owes] at raw
  obtain ⟨X, ps, idX, queue, free, mem, all⟩ :=
    owed_queue (x := x) (st := { x with pending := rest, steps := x.steps + 1 }) (next_other here live head owes)
      (List.mem_of_find?_eq_some here) rfl raw
  subst id
  exact ⟨X, ps, idX, queue, free, mem, all⟩

/-- A cleanup owed is still owed after a step that is none. -/
theorem stays [Code C P] {c : C} {env : Env} {src : StepSource} (step : stepAt c env a src = some n)
    (inv : FrameStep.Inv a) (nd : (a.strands.map (·.id)).Nodup) (open_ : src ≠ .terminate)
    (head : a.sourceCleans src = false) {q : Pending} (mem : q ∈ owedAll a) (cleanup : a.cleanupEntry q = true) :
    q ∈ owedAll n := by
  obtain ⟨t, ht, hq⟩ := mem_owedAll.mp mem
  have look : a.strand? t.id = some t := strand?_of_nodup nd ht
  by_cases e : t.id = src.concerns
  · cases src with
    | terminate => exact absurd rfl open_
    | strand s =>
      have e : t.id = s := e
      rw [e] at look
      cases owes : t.pending with
      | nil =>
        rw [owes] at hq
        cases hq
      | cons p rest =>
        obtain ⟨X, ps, _, queue, _, hX, _⟩ := stepped_queue step head look owes
        obtain ⟨_, _, _, here', live, _⟩ := strand_shape step
        obtain rfl := Option.some.inj (look.symm.trans here')
        have other := next_other look live head owes
        rw [owes] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [cleanup] at other
          cases other
        · refine mem_owedAll.mpr ⟨X, hX, ?_⟩
          rw [queue]
          exact List.mem_append_right _ hq
    | host s =>
      have e : t.id = s := e
      rw [e] at look
      obtain ⟨x, md, _, _, _, _, _, _, here, _, strands, _⟩ := host_shape step
      obtain rfl := Option.some.inj (look.symm.trans here)
      refine mem_owedAll.mpr ⟨{ t with mode := md }, ?_, hq⟩
      rw [strands]
      exact OwedEnds.self_setStrand ht rfl
  · have same : n.strand? t.id = a.strand? t.id := Classical.byContradiction fun no => by
      have none := ((FrameStep.stepAt_rel inv step).strands t.id e no).1
      rw [look] at none
      cases none
    rw [look] at same
    exact mem_owedAll.mpr ⟨t, List.mem_of_find?_eq_some same, hq⟩

/-- A step that is no cleanup queues no release of a frozen or one-word
object's root. -/
theorem brings [Code C P] {c : C} {env : Env} {src : StepSource} (step : stepAt c env a src = some n)
    (nd : (a.strands.map (·.id)).Nodup) (open_ : src ≠ .terminate) (head : a.sourceCleans src = false)
    {p : Place} {w : Owned → List ObjId} {o : ObjId} (root : IsRoot p.root o)
    (mem : Pending.release p w ∈ owedAll n) : Pending.release p w ∈ owedAll a := by
  obtain ⟨t, ht, hq⟩ := mem_owedAll.mp mem
  cases src with
  | terminate => exact absurd rfl open_
  | strand s =>
    obtain ⟨x, _, _, here, _⟩ := strand_shape step
    have hx : x ∈ a.strands := List.mem_of_find?_eq_some here
    cases owes : x.pending with
    | nil =>
      have empty : ∀ t ∈ a.strands, t.id = s → t.pending = [] := by
        intro t ht e
        have same : t = x := Option.some.inj ((strand?_of_nodup nd ht).symm.trans (by rw [e]; exact here))
        rw [same]
        exact owes
      rcases (keptWalk c env s).step (Kept.refl s a) step empty t ht with ⟨old, _⟩ | ⟨_, free⟩ | none
      · exact mem_owedAll.mpr ⟨t, old, hq⟩
      · exact absurd root (free _ _ _ hq)
      · rw [none] at hq
        cases hq
    | cons q rest =>
      obtain ⟨X, ps, _, queue, free, _, all⟩ := stepped_queue step head here owes
      rcases all t ht with rfl | ⟨old, _⟩
      · rw [queue] at hq
        rcases List.mem_append.mp hq with hq | hq
        · exact absurd root (free _ _ _ hq)
        · exact mem_owedAll.mpr ⟨x, hx, by rw [owes]; exact List.mem_cons_of_mem _ hq⟩
      · exact mem_owedAll.mpr ⟨t, old, hq⟩
  | host s =>
    obtain ⟨x, md, _, _, _, _, _, _, here, _, strands, _⟩ := host_shape step
    rw [strands] at ht
    rcases mem_set ht with rfl | ⟨old, _⟩
    · exact mem_owedAll.mpr ⟨x, List.mem_of_find?_eq_some here, hq⟩
    · exact mem_owedAll.mpr ⟨t, old, hq⟩

end StepQueue
end Kernel
