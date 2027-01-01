module

public import Whitefoot.CallProof.WindowOrigins
public import Whitefoot.ConcurrencyProof.StepUses
public import Whitefoot.RowCover
public import Whitefoot.ConcurrencyProof.MemberBeside

/-! # What makes each access of a step (#2158)

`cause` says of access `k` of a step what made it: access `k` of the row the
strand ran, the control the row ended with (`ByControl`), a step the strand
owed, the join it was at, its atomic statement's guard, or a host's outcome.
Each says which place of the machine, or of the control, the access is at.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the statements of `RowCover.lean`.
-/

@[expose] public section


namespace Kernel.CallProof

open ReplaySides (Adds Still bindEvents_still activationEnd_still)

section
variable {P : Type}

/-- The access an event is. -/
def access? : EvKind → Option Access
  | .access a => some a
  | _ => none

/-- An event that is no access, or one of those `S` has. -/
def Among (S : Access → Prop) (k : EvKind) : Prop := ∀ a, k = .access a → S a

theorem Among.still {S : Access → Prop} {k : EvKind} (h : Still k) : Among S k := fun a e => absurd e (h.access a)

theorem Among.one {S : Access → Prop} {a : Access} (h : S a) : Among S (.access a) := by
  rintro _ ⟨⟩
  exact h

theorem Among.mono {S S' : Access → Prop} {k : EvKind} (h : Among S k) (sub : ∀ a, S a → S' a) : Among S' k :=
  fun a e => sub a (h a e)

/-- One event, which is no access. -/
local macro "silent" : term => `(fun k hk => by rw [List.mem_singleton.mp hk]; exact fun _ e => nomatch e)

/-- An access a control makes in its own step, run by record `st` in frame `f`
at machine `m`. -/
inductive ByControl (m : Machine P) (st : Strand P) (f : Frame P) (ctl : Control P) : Access → Prop
  /-- A write at a place the control names. -/
  | named (q : Place) (mem : q ∈ ctl.callWrites ∨ q ∈ ctl.ownPlaces)
      (adm : ({ kind := .write, place := st.reached q } : Access).admitted st.writes = true) :
      ByControl m st f ctl { kind := .write, place := st.reached q }
  /-- The consumption of the handle a close ends. -/
  | closed (q : Place) (mem : q ∈ ctl.ownPlaces)
      (adm : ({ kind := .consume, place := st.reached q } : Access).admitted st.writes = true) :
      ByControl m st f ctl { kind := .consume, place := st.reached q }
  /-- The write of a result at its destination. -/
  | returned (q : Place) (mem : q ∈ f.dests) (vs : List Owned) (ret : ctl = .ret vs)
      (adm : ({ kind := .write, place := st.reached q } : Access).admitted st.writes = true) :
      ByControl m st f ctl { kind := .write, place := st.reached q }
  /-- The result that a context's last return discards. -/
  | discarded (vs : List Owned) (ret : ctl = .ret vs) :
      ByControl m st f ctl { kind := .write, place := discardedResultPlace f.act }
  /-- What the object a creation makes holds. -/
  | created (kind : ObjKind) (walk : Owned → List ObjId) (v : Owned) (dest : Place) (next : P)
      (is : ctl = .create kind walk v dest next) :
      ByControl m st f ctl { kind := .write, place := ⟨kind.root (f.origin, (m.counts f.origin).creations), []⟩ }

section
variable {env : Env} {m n : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {accs : List Access} {eff es : List Effect}

theorem named_write {q : Place} (mem : q ∈ ctl.callWrites ∨ q ∈ ctl.ownPlaces)
    (adm : ({ kind := .write, place := st.reached q } : Access).admitted st.writes = true) :
    Among (ByControl m st f ctl) (.access { kind := .write, place := st.reached q }) :=
  .one (.named q mem adm)

theorem zip_writes {ds : List Place} {vs : List Held} {S : Access → Prop}
    (each : ∀ q ∈ ds, ({ kind := .write, place := st.reached q } : Access).admitted st.writes = true →
      S { kind := .write, place := st.reached q }) :
    ∀ pr ∈ (ds.map st.reached).zip vs, ({ kind := .write, place := pr.1 } : Access).admitted st.writes = true →
      Among S (.access { kind := .write, place := pr.1 }) := by
  intro pr h adm
  obtain ⟨d, mem, hd⟩ := List.mem_map.mp (List.of_mem_zip h).1
  rw [← hd] at adm ⊢
  exact .one (each d mem adm)

theorem return_accesses {vs : List Owned} (step : applyControl env m st f fs (.ret vs) accs eff = .next n es) :
    Adds (Among (ByControl m st f (.ret vs))) m n := by
  have h := Adds.refl (R := Among (ByControl m st f (.ret vs))) m
  have still : ∀ k, Still k → Among (ByControl m st f (.ret vs)) k := fun _ => .still
  have put : ∀ {ws : List Held}, ∀ pr ∈ (f.dests.map st.reached).zip ws,
      ({ kind := .write, place := pr.1 } : Access).admitted st.writes = true →
        Among (ByControl m st f (.ret vs)) (.access { kind := .write, place := pr.1 }) :=
    zip_writes fun q mem adm => .returned q mem vs rfl adm
  simp only [applyControl] at step
  split at step
  · cases step
  split at step
  · cases step
    refine Adds.emit (h.finish _) fun k hk => ?_
    exact still k (ReplaySides.still_one hk ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩)
  cases fs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte] at step
    repeat' (split at step <;> try (rename_i hc; simp at hc; done))
    all_goals first
      | (cases step; done)
      | (cases step; exact h.set _)
      | (cases step; exact (h.lastReturn still _ _).set _)
      | (rename_i written
         cases step
         exact Adds.set (h.write written still fun _ => .one (.discarded vs rfl)) _)
  | cons g gs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at step
    repeat' (split at step <;> try (rename_i hc; simp at hc; done))
    all_goals first
      | (cases step; done)
      | (cases step
         exact (((h.emit fun k hk => still k (activationEnd_still _ _ k hk)).dropOne _).writes ‹_›
           still (by
             first
               | exact put
               | exact fun _ h => by cases h
               | (intro pr hpr
                  split at hpr
                  · exact put pr hpr
                  · cases hpr))).set _)

theorem end_handle {T : Machine P} {S : Access → Prop} {s : StrandId} {x : ObjId} {dest : Option Place} {ps : List Pending}
    (h : Adds (Among S) T m) (ok : endHandle m s x dest = .ok (n, ps)) : Adds (Among S) T n :=
  StepUses.endOne h (fun _ e => nomatch e) ok

/-- The accesses a control makes in its own step. -/
theorem control_accesses (step : applyControl env m st f fs ctl accs eff = .next n es) :
    Adds (Among (ByControl m st f ctl)) m n := by
  have h := Adds.refl (R := Among (ByControl m st f ctl)) m
  have still : ∀ k, Still k → Among (ByControl m st f ctl) k := fun _ => .still
  have binds : ∀ act args, ∀ k ∈ bindEvents act args, Among (ByControl m st f ctl) k :=
    fun act args k hk => still k (bindEvents_still act args k hk)
  cases ctl with
  | goto next =>
    simp only [applyControl] at step
    cases step
    exact h.set _
  | call entry args dests resume =>
    simp only [applyControl] at step
    cases step
    exact (((h.store _).emit (binds _ _)).counts _ _).set _
  | ret results => exact return_accesses step
  | tail entry args rel =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | contradiction
      | (cases step; exact (((h.store _).emit (binds _ _)).counts _ _).set _)
  | start entry args dest next walk =>
    simp only [applyControl] at step
    cases step
    refine Adds.set (Adds.emit (Adds.counts ?_ _ _) fun k hk => ?_) _
    · exact Adds.same h rfl
    rcases List.mem_cons.mp hk with rfl | hk
    · exact still _ ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩
    · exact binds _ _ k hk
  | join next =>
    simp only [applyControl] at step
    cases step
    exact h.set _
  | joinOne dest next =>
    simp only [applyControl] at step
    split at step
    · cases step
      exact h.set _
    · cases step
  | overlap entries cells next =>
    simp only [applyControl] at step
    split at step
    · cases step
      exact (((h.counts _ _).launch still).same (u := Machine.noteLaunch _ _ _ _) rfl).set _
    · cases step
      refine Adds.set (Adds.same (u := Machine.noteLaunch _ _ _ _) (Adds.emit ?_ ?_) rfl) _
      · refine Adds.same h ?_
        exact (ReplaySides.inOrderTrace _ _ _ _ _).trans rfl
      · intro k hk
        obtain ⟨⟨g, entry, args⟩, _, hk'⟩ := List.mem_flatMap.mp hk
        exact binds _ _ k hk'
  | create kind walk value dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i w created
    cases step
    exact ((h.creation created still (.one (.created kind walk value dest next rfl))
      (named_write (.inr (by simp [Control.ownPlaces])))).counts _ _).set _
  | share obj dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i w shared
    cases step
    exact (h.shared shared still (named_write (.inr (by simp [Control.ownPlaces])))).set _
  | close handle dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i done
    cases step
    simp only [Kernel.close] at done
    split at done <;> try contradiction
    rename_i hd _ _ _
    simp only [Access.defined, Bool.and_eq_true] at hd
    refine Adds.set (end_handle (Adds.emit (h.store _) fun k hk => ?_) done) _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact .one (.closed handle (by simp [Control.ownPlaces]) hd.2)
    · exact fun _ e => nomatch e
  | scopeExit ends rel next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    cases step
    apply Adds.set
    split
    · exact h
    · exact h.emit silent
  | atomicBegin k hd next =>
    simp only [applyControl] at step
    split at step
    · cases step
    · split at step
      · rename_i began
        cases step
        refine Adds.set (beginStatements_keeps
          (R := fun u => Adds (Among (ByControl m st f (.atomicBegin k hd next))) m u) (fun _ kept one => ?_) h began) _
        simp only [beginStatement] at one
        repeat' split at one
        all_goals first
          | contradiction
          | (cases one
             exact Adds.emit (kept.obj _ _) silent)
      · cases step
  | atomicEnd next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i done
    cases step
    have each : ∀ {os : List ObjId} {a b : Machine P} {ps : List Pending},
        Adds (Among (ByControl m st f (.atomicEnd next))) m a → completeStatement a st.id os = .ok (b, ps) →
        Adds (Among (ByControl m st f (.atomicEnd next))) m b := by
      intro os
      induction os with
      | nil =>
        intro a b ps h ok
        cases ok
        exact h
      | cons o os ih =>
        intro a b ps h ok
        rw [completeStatement] at ok
        split at ok <;> try contradiction
        rename_i first
        split at ok <;> try contradiction
        rename_i rest
        cases ok
        exact ih (end_handle (h.emit silent) first) rest
    exact (each h done).set _
  | host fn args waits dest targets next =>
    simp only [applyControl] at step
    split at step
    · split at step
      · cases step
      · cases step
        exact Adds.set (Adds.emit (Adds.counts h _ _) silent) _
    · split at step
      · cases step
      · rename_i first
        split at step
        · rename_i last
          cases step
          have began := (Adds.writes (Adds.emit (Adds.counts h _ _) silent) first still
            (zip_writes fun q mem adm => .named q (.inl (List.mem_cons_of_mem _ mem)) adm))
          exact Adds.set (Adds.write began last still (named_write (.inl List.mem_cons_self))) _
        · cases step
  | input dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i w written
    cases step
    exact ((h.write written still (named_write (.inr (by simp [Control.ownPlaces])))).counts _ _).set _
  | endExecution fn args status dest =>
    simp only [applyControl] at step
    split at step
    · contradiction
    · cases step
      refine Adds.counts (Adds.emit (h.finish _) fun k hk => ?_) _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> exact still _ ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩

end

/-! ## The other steps -/

/-- The access reads, or its root admits it under what a strand holds. So one at
a constant or a frozen value reads (`Allowed.reads`). -/
def Allowed (a : Access) : Prop := a.kind = .read ∨ ∃ hs, a.admitted hs = true

theorem Allowed.reads {a : Access} (h : Allowed a) (root : (∃ k, a.place.root = .constant k) ∨ ∃ o, a.place.root = .frozen o) :
    a.writes = false := by
  have kind : a.kind = .read := by
    rcases h with kind | ⟨hs, adm⟩
    · exact kind
    · unfold Access.admitted at adm
      rcases root with ⟨k, root⟩ | ⟨o, root⟩ <;> rw [root] at adm <;> exact eq_of_beq adm
  unfold Access.writes
  rw [kind]
  rfl

/-- Direct reads at a join use a child's own numbered copy, even
when the joining strand would redirect the target elsewhere. -/
inductive JoinedCopy (store : Store) (acts : List ActId) (cells : List Cell) : Nat → Path → Prop
  | part (cl : CellPart) (mem : cl ∈ joinedParts store acts 0 cells) :
      JoinedCopy store acts cells cl.index cl.sub
  | family (i : Nat) (cl : Cell) (at_ : cells[i]? = some cl) (many : cl.elements.isSome = true) :
      JoinedCopy store acts cells i []

private theorem family_read_at {acts : List ActId} {k : EvKind} :
    ∀ {cells : List Cell} {i : Nat}, k ∈ familyReads acts i cells →
      ∃ a ∈ acts, ∃ j cl, cells[j]? = some cl ∧ cl.elements.isSome = true ∧
        k = .access { kind := .read, place := copyPlace a (i + j) }
  | [], _, h => by cases h
  | c :: cs, i, h => by
    rcases List.mem_append.mp h with h | h
    · split at h
      · rename_i many
        obtain ⟨a, mem, rfl⟩ := List.mem_map.mp h
        exact ⟨a, mem, 0, c, rfl, many, rfl⟩
      · cases h
    · obtain ⟨a, mem, j, cl, at_, many, eq⟩ := family_read_at h
      exact ⟨a, mem, j + 1, cl, by simpa using at_, many, by rw [show i + (j + 1) = i + 1 + j by omega]; exact eq⟩

/-- An access of a step that runs no row, made by the strand of record `x` at
machine `m`, the host's production of its outcome among them. -/
inductive Late (m : Machine P) (x : Strand P) : Access → Prop
  | release {p : Place} {walk : Owned → List ObjId} {rest : List Pending} (owes : x.pending = .release p walk :: rest) :
      Late m x { kind := .consume, place := p }
  /-- The state of an object that ends goes to its close's destination. -/
  | emptied {o : ObjId} {p : Place} {rest : List Pending} {ob : Obj} (owes : x.pending = .endOfLife o (some p) :: rest)
      (found : m.obj? o = some ob) : Late m x { kind := .consume, place := ⟨ob.kind.root o, []⟩ }
  | given {o : ObjId} {p : Place} {rest : List Pending} (owes : x.pending = .endOfLife o (some p) :: rest) :
      Late m x { kind := .write, place := p }
  | copied {ids : List StrandId} {cells : List Cell} {next : P} (act : ActId) (i : Nat) (l : Path)
      (owes : x.pending = [])
      (mode : x.mode = .joining ids cells next) (child : act ∈ ids.map fun z => (z, 0))
      (source : JoinedCopy m.store (ids.map fun z => (z, 0)) cells i l) :
      Late m x { kind := .read, place := ⟨(copyPlace act i).root, l⟩ }
  | reduced {ids : List StrandId} {cells : List Cell} {next : P} {cl : CellPart} {a : Access} (owes : x.pending = [])
      (mode : x.mode = .joining ids cells next) 
      (mem : cl ∈ joinedParts m.store (ids.map fun i => (i, 0)) 0 cells) (here : a.place = x.reached cl.cell)
      (allowed : Allowed a) : Late m x a
  | joined {ids : List StrandId} {cells : List Cell} {next : P} {i : StrandId} {y : Strand P} {d : Place}
      (owes : x.pending = []) (mode : x.mode = .joining ids cells next) (mem : i ∈ ids) (look : m.strand? i = some y)
      (to : y.resultTo = some d) (allowed : Allowed { kind := .write, place := x.reached d }) : Late m x { kind := .write, place := x.reached d }
  | word {o : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P} {p : Place} {w : ObjId} (owes : x.pending = [])
      (mode : x.mode = .atomic o h seen next) (root : p.root = .word w) : Late m x { kind := .read, place := p }
  | test {o : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P} {reads : List Access} {a : Access}
      (owes : x.pending = []) (mode : x.mode = .atomic o h seen next) (all : h.words[seen.length]? = none)
      (tested : evalTest (h.held o) (h.test (seen.map (·.1))) m.store [] = .ok (true, reads)) (mem : a ∈ reads) : Late m x a
  | resumed {k : Nat} {dest : Place} {targets : List Place} {next : P} {v : Held} (owes : x.pending = [])
      (mode : x.mode = .host k dest targets next (some v)) (allowed : Allowed { kind := .write, place := x.reached dest }) :
      Late m x { kind := .write, place := x.reached dest }
  | produced {k : Nat} {dest q : Place} {targets : List Place} {next : P}
      (mode : x.mode = .host k dest targets next none) (mem : q ∈ targets)
      (allowed : Allowed { kind := .write, place := x.reached q }) : Late m x { kind := .write, place := x.reached q }

section
variable {m n u : Machine P} {x st : Strand P} {es : List Effect} {s : StrandId}

theorem emit_strand (m : Machine P) (y : StrandId) (ks : List EvKind) (i : StrandId) :
    (m.emit y ks).strand? i = m.strand? i := by
  unfold Machine.emit
  split <;> rfl

theorem strand?_write {hs : List ObjId} {p : Place} {v : Held} (ok : lifecycleWrite m s hs p v = .ok n)
    (i : StrandId) : n.strand? i = m.strand? i := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  cases ok
  rw [emit_strand]
  rfl

theorem reduced_accesses {r : StrandReach} {acts : List ActId} {S : Access → Prop} {cl : CellPart}
    (h : Adds (Among S) m n) (copies : ∀ act ∈ acts, S { kind := .read, place := cl.copy act })
    (own : ∀ a : Access, a.place = cl.cell.redirectBy r.redirect → Allowed a → S a) (ok : reduceCell n s r acts cl = .ok u) :
    Adds (Among S) m u ∧ ∀ i, u.strand? i = n.strand? i := by
  have reads : ∀ k ∈ acts.map fun a => EvKind.access { kind := .read, place := cl.copy a }, Among S k := by
    intro k hk
    obtain ⟨a, mem, rfl⟩ := List.mem_map.mp hk
    exact .one (copies a mem)
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · refine ⟨(h.emit fun k hk => ?_).write ok (fun _ => .still) fun adm => .one (own _ rfl (.inr ⟨_, adm⟩)), fun i => ?_⟩
        · rcases List.mem_cons.mp hk with rfl | hk
          · exact .one (own _ rfl (.inl rfl))
          · exact reads k hk
        · rw [strand?_write ok, emit_strand]
    · cases ok
  · split at ok
    · exact ⟨(h.emit reads).write ok (fun _ => .still) fun adm => .one (own _ rfl (.inr ⟨_, adm⟩)), fun i => by
        rw [strand?_write ok, emit_strand]⟩
    · cases ok
      exact ⟨h.emit reads, fun i => emit_strand _ _ _ _⟩

theorem parts_reduced {r : StrandReach} {acts : List ActId} {S : Access → Prop}
    : ∀ {parts : List CellPart} {n u : Machine P},
    (∀ cl ∈ parts, ∀ act ∈ acts, S { kind := .read, place := cl.copy act }) →
    (∀ cl ∈ parts, ∀ a : Access, a.place = cl.cell.redirectBy r.redirect → Allowed a → S a) →
    Adds (Among S) m n → reduceParts n s r acts parts = .ok u → Adds (Among S) m u ∧ ∀ i, u.strand? i = n.strand? i
  | [], _, _, _, _, h, ok => by
    cases ok
    exact ⟨h, fun _ => rfl⟩
  | cl :: cs, n, u, copies, own, h, ok => by
    rw [reduceParts] at ok
    split at ok
    · rename_i _ first
      have one := reduced_accesses h (copies cl List.mem_cons_self) (own cl List.mem_cons_self) first
      have rest := parts_reduced (fun cl mem => copies cl (List.mem_cons_of_mem _ mem))
        (fun cl mem => own cl (List.mem_cons_of_mem _ mem)) one.1 ok
      exact ⟨rest.1, fun i => (rest.2 i).trans (one.2 i)⟩
    · cases ok

theorem all_reduced {r : StrandReach} {acts : List ActId} {S : Access → Prop}
    {cells : List Cell} {n u : Machine P}
    (copies : ∀ act ∈ acts, ∀ i l, JoinedCopy m.store acts cells i l →
      S { kind := .read, place := ⟨(copyPlace act i).root, l⟩ })
    (same : n.store = m.store) (own : ∀ cl ∈ joinedParts m.store acts 0 cells, ∀ a : Access, a.place = cl.cell.redirectBy r.redirect → Allowed a → S a)
    (h : Adds (Among S) m n) (ok : reduceCells n s r acts 0 cells = .ok u) :
    Adds (Among S) m u ∧ ∀ i, u.strand? i = n.strand? i := by
  unfold reduceCells at ok
  have done := parts_reduced (S := S) (fun cl mem act child =>
    copies act child _ _ (.part cl (by rw [← same]; exact mem)))
    (fun cl mem => own cl (by rw [← same]; exact mem)) (h.emit fun k hk => by
      obtain ⟨z, child, j, cl, at_, many, eq⟩ := family_read_at hk
      rw [Nat.zero_add] at eq
      rw [eq]
      exact .one (copies z child j [] (.family j cl at_ many))) ok
  exact ⟨done.1, fun i => (done.2 i).trans (emit_strand _ _ _ _)⟩

theorem result_accesses {r : StrandReach} {S : Access → Prop} {ids₀ : List StrandId}
    (own : ∀ i ∈ ids₀, ∀ y d, m.strand? i = some y → y.resultTo = some d →
      Allowed { kind := .write, place := d.redirectBy r.redirect } → S { kind := .write, place := d.redirectBy r.redirect }) :
    ∀ {ids : List StrandId} {n u : Machine P}, (∀ i ∈ ids, i ∈ ids₀) → (∀ i, n.strand? i = m.strand? i) →
    Adds (Among S) m n → joinResults n s r ids = .ok u → Adds (Among S) m u
  | [], _, _, _, _, h, ok => by
    cases ok
    exact h
  | i :: is, n, u, sub, same, h, ok => by
    have later : ∀ i ∈ is, i ∈ ids₀ := fun i mem => sub i (List.mem_cons_of_mem _ mem)
    rw [joinResults] at ok
    split at ok
    · rename_i y look
      split at ok
      · rename_i d v to _
        split at ok
        · rename_i hw
          exact result_accesses own later (fun i => (strand?_write hw i).trans (same i))
            (h.write hw (fun _ => .still) fun adm =>
              .one (own i (sub i List.mem_cons_self) y d ((same i).symm.trans look) to (.inr ⟨_, adm⟩))) ok
        · cases ok
      · cases ok
      · exact result_accesses own later same h ok
    · exact result_accesses own later same h ok

theorem pending_accesses {p : Pending} {rest : List Pending} (owes : x.pending = p :: rest)
    (raw : pendingStep m st p = .next n es) : Adds (Among (Late m x)) m n := by
  have h := Adds.refl (R := Among (Late m x)) m
  have still : ∀ k, Still k → Among (Late m x) k := fun _ => .still
  cases p with
  | release p walk =>
    simp only [pendingStep] at raw
    split at raw <;> try contradiction
    rename_i v pend done
    cases raw
    apply Adds.set
    unfold Kernel.release at done
    split at done <;> try contradiction
    rename_i w store _ _
    have changed : Adds (Among (Late m x)) m
        (({ m with store } : Machine P).emit st.id [.access { kind := .consume, place := p }]) :=
      (h.store store).emit fun k hk => by
        rw [List.mem_singleton.mp hk]
        exact .one (.release owes)
    have many : ∀ {a b : Machine P} {xs : List ObjId} {ps : List Pending}, Adds (Among (Late m x)) m a →
        endHandles a st.id xs = .ok (b, ps) → Adds (Among (Late m x)) m b := by
      intro a b xs
      induction xs generalizing a with
      | nil =>
        intro ps h ok
        cases ok
        exact h
      | cons y ys ih =>
        intro ps h ok
        rw [endHandles] at ok
        split at ok <;> try contradiction
        rename_i first
        split at ok <;> try contradiction
        rename_i rest
        cases ok
        exact ih (end_handle h first) rest
    repeat' split at done
    all_goals first
      | (cases done; exact changed)
      | exact many changed done
      | exact many (changed.emit silent) done
  | endOfLife o r =>
    simp only [pendingStep] at raw
    split at raw <;> try contradiction
    rename_i done
    cases raw
    apply Adds.set
    simp only [endOfLife] at done
    split at done <;> try contradiction
    rename_i ob found
    split at done <;> try contradiction
    have event := (h.obj o { ob with live := false }).emit (s := st.id) (ks := [.endOfLife o r.isSome])
      silent
    cases r with
    | none =>
      simp only at done
      split at done <;> try contradiction
      cases done
      exact event
    | some r =>
      simp only at done
      split at done <;> try contradiction
      split at done <;> try contradiction
      split at done <;> try contradiction
      cases done
      refine (event.store _).emit fun k hk => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact .one (.emptied owes found)
      · exact .one (.given owes)
  | drop act =>
    simp only [pendingStep] at raw
    split at raw
    · cases raw
    · cases raw
      exact ((h.emit fun k hk => still k (activationEnd_still _ _ k hk)).dropOne _).set _

theorem atomic_accesses {o : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P} (owes : x.pending = [])
    (mode : x.mode = .atomic o h seen next) (raw : atomicStep m st o h seen next = .next n es) :
    Adds (Among (Late m x)) m n := by
  have start := Adds.refl (R := Among (Late m x)) m
  simp only [atomicStep] at raw
  split at raw
  · split at raw
    · rename_i root _ _
      cases raw
      refine (start.emit fun k hk => ?_).set _
      rw [List.mem_singleton.mp hk]
      exact .one (.word owes mode root)
    · cases raw
  · rename_i all
    split at raw
    · cases raw
    · split at raw
      · cases raw
      · rename_i reads tested
        cases raw
        refine (start.emit fun k hk => ?_).set _
        rcases List.mem_append.mp hk with hk | hk
        · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of hk
          exact fun _ e => nomatch e
        · obtain ⟨a, mem, rfl⟩ := List.mem_map.mp hk
          exact .one (.test owes mode all tested mem)
      · split at raw
        · cases raw
          exact start.set _
        · cases raw

theorem produced_accesses {env : Env} (ok : produceStep env m s = some n) :
    ∃ x, m.strand? s = some x ∧ Adds (Among (Late m x)) m n := by
  unfold produceStep at ok
  split at ok <;> try contradiction
  rename_i st look
  split at ok <;> try contradiction
  rename_i k dest targets next mode
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok u =>
    change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases ok
    obtain ⟨new, tr, each⟩ : Adds (Among (Late m st)) m u :=
      Adds.writes ((Adds.refl m).emit fun k hk => by
          rw [List.mem_singleton.mp hk]
          exact fun _ e => nomatch e) hpairs (fun _ => .still)
        (zip_writes fun q mem adm => .produced mode mem (.inr ⟨_, adm⟩))
    refine ⟨st, look, _, Machine.markHost_append tr, fun e he => ?_⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact each e' he'

end
end

/-! ## One step -/

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {m n b : Machine P} {s : StrandId} {x : Strand P}
  {src : StepSource} {k : Nat} {a : Access}

/-- What made access `k` of a step of the strand of record `x` at `m`, or of the
host for it. -/
inductive Cause (c : C) (m : Machine P) (x : Strand P) (k : Nat) (a : Access) : Prop
  | row {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
      (ran : StepUses.Ran c m x f callers store evs ctl)
      (here : ((RowEvent.accesses evs)[k]?).map (rowStamp c m store x f callers ctl).access = some a)
  | control {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
      (ran : StepUses.Ran c m x f callers store evs ctl) (made : ByControl m x f ctl a)
      (after : (RowEvent.accesses evs).length ≤ k)
  | late (made : Late m x a)

/-- The accesses of a list of events. -/
def accessesOf (es : List Event) : List Access := es.filterMap fun e => access? e.kind

theorem accesses_row (w : WindowStamp) (evs : List RowEvent) :
    (w.kinds evs).filterMap access? = (RowEvent.accesses evs).map w.access := by
  induction evs with
  | nil =>
    unfold WindowStamp.kinds
    cases w.boundary <;> rfl
  | cons e es ih =>
    cases e with
    | access a _ => exact congrArg (List.cons (w.access a)) ih
    | refBind => exact ih

theorem stamped_lists (recs : m.record = true) (y : StrandId) (store : Store)
    (evs : List RowEvent) (w : WindowStamp) :
    StepUses.Lists m ((({ m with store } : Machine P).emit y (w.kinds evs)).noteClaims
      (RowEvent.accesses evs)) (w.kinds evs) := by
  refine StepUses.Lists.same (StepUses.Lists.same (m := { m with store })
    (StepUses.Lists.emit _ y _ recs) rfl) ?_
  exact PlaceFrame.trace_note _ _

theorem accesses_plain (evs : List RowEvent) :
    (evs.map RowEvent.toEvKind).filterMap access? = RowEvent.accesses evs := by
  induction evs with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | access a _ => exact congrArg (List.cons a) ih
    | refBind => exact ih

/-- The accesses of the events a step appends are those of the step. -/
theorem step_accesses {es : List Event} (tr : n.trace.toList = m.trace.toList ++ es) :
    accessesOf es = (stepAccesses m n).map Prod.snd := by
  have step : stepEvents m n = es := by
    unfold stepEvents
    rw [tr, List.drop_left' (by simp)]
  unfold accessesOf stepAccesses
  rw [step, List.map_filterMap]
  congr 1
  funext e
  cases h : e.kind <;> simp [access?]

/-- The accesses a step appends, in order. -/
theorem access_at {es : List Event} (tr : n.trace.toList = m.trace.toList ++ es)
    (here : (stepAccesses m n)[k]? = some (s, a)) :
    (accessesOf es)[k]? = some a ∧ ∃ e ∈ es, e.strand = s ∧ e.kind = .access a := by
  have step : stepEvents m n = es := by
    unfold stepEvents
    rw [tr, List.drop_left' (by simp)]
  refine ⟨by rw [step_accesses tr, List.getElem?_map, here]; rfl, ?_⟩
  have mem := List.mem_of_getElem? here
  unfold stepAccesses at mem
  rw [step] at mem
  obtain ⟨e, he, is⟩ := List.mem_filterMap.mp mem
  refine ⟨e, he, ?_⟩
  cases h : e.kind <;> rw [h] at is <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at is
  exact ⟨is.1, by rw [is.2]⟩

theorem late_cause (adds : Adds (Among (Late m x)) m n) (here : (stepAccesses m n)[k]? = some (s, a)) :
    Cause c m x k a := by
  obtain ⟨es, tr, each⟩ := adds
  obtain ⟨_, e, he, _, kind⟩ := access_at tr here
  exact .late (each e he a kind)

theorem row_cause {es : List Effect} (recs : m.record = true) (owes : x.pending = []) (mode : x.mode = .run)
    (raw : rowStep c env m { x with steps := x.steps + 1 } = .next n es)
    (here : (stepAccesses m n)[k]? = some (s, a)) : Cause c m x k a := by
  unfold rowStep at raw
  split at raw
  · cases raw
  rename_i f callers frames
  split at raw
  · cases raw
  rename_i store evs ctl row
  have ran : StepUses.Ran c m x f callers store evs ctl := ⟨owes, mode, frames, row⟩
  dsimp only at raw
  let w := rowStamp c m store x f callers ctl
  obtain ⟨es₁, tr₁, kinds⟩ := stamped_lists recs x.id store evs w
  have counts : ∀ o, (((({ m with store } : Machine P).emit x.id (w.kinds evs)).noteClaims
      (RowEvent.accesses evs)).counts o) = m.counts o := fun o => by
    rw [Strands.noteClaims_counts, StepWalk.counts_emit]
    rfl
  change applyControl env ((({ m with store } : Machine P).emit x.id (w.kinds evs)).noteClaims
    (RowEvent.accesses evs)) _ f callers ctl _ _ = .next n es at raw
  obtain ⟨es₂, tr₂, each⟩ := control_accesses raw
  rw [tr₁, List.append_assoc] at tr₂
  obtain ⟨at_, _⟩ := access_at tr₂ here
  unfold accessesOf at at_
  rw [List.filterMap_append] at at_
  have first : es₁.filterMap (fun e => access? e.kind) = (RowEvent.accesses evs).map w.access := by
    rw [← accesses_row, ← kinds, List.filterMap_map]
    rfl
  rw [first] at at_
  by_cases less : k < (RowEvent.accesses evs).length
  · rw [List.getElem?_append_left (by simpa using less), List.getElem?_map] at at_
    exact .row ran at_
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega)] at at_
    obtain ⟨e, he, is⟩ := List.mem_filterMap.mp (List.mem_of_getElem? at_)
    have what : e.kind = .access a := by
      cases h : e.kind <;> rw [h] at is <;> simp only [access?, Option.some.injEq, reduceCtorEq] at is
      rw [is]
    refine .control ran ?_ (Nat.le_of_not_lt less)
    cases each e he a what with
    | named q mem adm => exact .named q mem adm
    | closed q mem adm => exact .closed q mem adm
    | returned q mem vs ret adm => exact .returned q mem vs ret adm
    | discarded vs ret => exact .discarded vs ret
    | created kind walk v dest next made =>
      rw [counts]
      exact .created kind walk v dest next made

theorem strand_cause {es : List Effect} (recs : m.record = true) (look : m.strand? s = some x)
    (raw : stepStrand c env m s = .next n es) {s' : StrandId} (here : (stepAccesses m n)[k]? = some (s', a)) :
    Cause c m x k a := by
  obtain ⟨hend, ⟨y, look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = y := Option.some.inj (look.symm.trans look')
  cases hp : x.pending with
  | cons p rest =>
    rw [stepStrand_pending hend look active room hp] at raw
    exact late_cause (pending_accesses hp raw) here
  | nil =>
    cases hm : x.mode with
    | run =>
      rw [stepStrand_row hend look active room hp hm] at raw
      exact row_cause recs hp hm raw here
    | atomic o hd seen next =>
      refine late_cause (atomic_accesses (es := es) (st := { x with steps := x.steps + 1 }) hp hm ?_) here
      rw [← raw]
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte]
    | host k dest targets next produced =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      split at raw
      · cases raw
      · split at raw
        · rename_i v _ hw
          cases raw
          refine late_cause (Adds.set (Adds.write ((Adds.refl m).emit fun k hk => ?_) hw (fun _ => .still)
            fun adm => .one (.resumed hp hm (.inr ⟨_, adm⟩))) _) here
          rw [List.mem_singleton.mp hk]
          exact fun _ e => nomatch e
        · cases raw
    | joining ids cells next =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      split at raw
      · cases raw
      split at raw <;> try contradiction
      rename_i first
      split at raw <;> try contradiction
      rename_i second
      cases raw
      have joins : ∀ k ∈ ids.map EvKind.join, Among (Late m x) k := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
        exact fun _ e => nomatch e
      have cellsDone := all_reduced (S := Late m x)
        (fun act child i l source => .copied act i l hp hm child source)
        (by unfold Machine.emit; split <;> rfl)
        (fun cl mem a here allowed => .reduced hp hm mem here allowed) ((Adds.refl m).emit joins) first
      have after := result_accesses (S := Late m x) (ids₀ := ids) (fun i mem y d look to allowed =>
        .joined hp hm mem look to allowed)
        (fun _ mem => mem) (fun i => (cellsDone.2 i).trans (emit_strand _ _ _ _)) cellsDone.1 second
      refine late_cause (Adds.set ?_ _) here
      refine Adds.same (after.emit (s := s) (ks := (ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd _))
        fun k hk => ?_) rfl
      obtain ⟨act, _, hk⟩ := List.mem_flatMap.mp hk
      exact .still (activationEnd_still _ _ k hk)

/-- Each access of a step an execution takes is of the strand the step concerns
and has a cause there. -/
theorem cause (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (here : (stepAccesses m n)[k]? = some (s, a)) :
    src.concerns = s ∧ src ≠ .terminate ∧ ∃ x, m.strand? s = some x ∧ Cause c m x k a := by
  have recs := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  have mem := List.mem_of_getElem? here
  unfold stepAccesses at mem
  obtain ⟨e, he, is⟩ := List.mem_filterMap.mp mem
  have fact : e.strand = s ∧ e.kind = .access a := by
    cases h : e.kind <;> rw [h] at is <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at is
    exact ⟨is.1, by rw [is.2]⟩
  have live : src ≠ .terminate := by
    rintro rfl
    simp only [stepAt] at step
    split at step
    · obtain ⟨_, tr, _⟩ := StepCounts.terminated recs step
      obtain ⟨_, d, hd, _, kind⟩ := access_at tr here
      rw [List.mem_singleton.mp hd] at kind
      cases kind
    · cases step
  have concerns : src.concerns = s :=
    ((MemberTogether.accessHere reach step live he fact.2).2.1.symm.trans fact.1)
  refine ⟨concerns, live, ?_⟩
  cases src with
  | terminate => exact absurd rfl live
  | strand s₀ =>
    obtain rfl : s₀ = s := concerns
    obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env m s₀ = some n)
    obtain ⟨_, ⟨x, look, _⟩, _⟩ := stepStrand_next_shape raw
    refine ⟨x, look, strand_cause (s' := s₀) (env := env) (n := b) recs look raw ?_⟩
    have eq := ReplaySteps.commitOf step raw
    subst eq
    exact here
  | host s₀ =>
    obtain rfl : s₀ = s := concerns
    simp only [stepAt] at step
    split at step
    · obtain ⟨x, look, adds⟩ := produced_accesses step
      exact ⟨x, look, late_cause adds here⟩
    · cases step

/-- The same run supplies the complete stamped batch before the control suffix. -/
theorem row_batch (reach : Reaches c env (Machine.start c) m) (step : stepBy c env m s = some n)
    (look : m.strand? s = some x) {f : Frame P} {fs : List (Frame P)} {store : Store} {evs : List RowEvent}
    {ctl : Control P} (ran : StepUses.Ran c m x f fs store evs ctl) :
    ∃ later, stepEvents m n = ((rowStamp c m store x f fs ctl).kinds evs).map
      (fun k => ({ strand := x.id, origin := m.originOf x.id, kind := k } : Event)) ++ later := by
  have recs := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  obtain ⟨m₂, es, control, done⟩ := ReplaySteps.rowNextOf step look ran.owes ran.mode ran.frames ran.row
  obtain ⟨later, tr, _⟩ := control_accesses control
  rw [Machine.afterStampedRow_eq, PlaceFrame.trace_note, ChildEvents.emit_trace ({ m with store } : Machine P) _ _ recs,
    List.append_assoc] at tr
  refine ⟨later, ?_⟩
  rw [done]
  change m₂.trace.toList.drop m.trace.size = _
  rw [tr, List.drop_left' (by simp)]
  rfl

/-- Recover the event and its boundary from one recorded execution. A caller
must still check the operation field to distinguish a forwarded summary. -/
theorem row_boundary_at (reach : Reaches c env (Machine.start c) m) (step : stepBy c env m s = some n)
    (look : m.strand? s = some x) {f : Frame P} {fs : List (Frame P)} {store : Store}
    {evs : List RowEvent} {ctl : Control P} (ran : StepUses.Ran c m x f fs store evs ctl)
    {boundary : WindowBoundary} (record : (rowStamp c m store x f fs ctl).boundary = some boundary)
    (here : (RowEvent.accesses evs)[k]? = some a) :
    (stepAccesses m n)[k]? = some (s, (rowStamp c m store x f fs ctl).access a) ∧
    (stepEvents m n)[evs.length]? = some { strand := s, origin := m.originOf s, kind := .window boundary } := by
  obtain ⟨later, batch⟩ := row_batch reach step look ran
  have found := stampedRowAt (b := boundary) batch record here
  rw [StepWalk.found_id look] at found
  exact found

/-- Publication can merge earlier extents and change receivers, but
keeps the operation and its ordered physical arguments. -/
private theorem published_operation {f g : Frame P} {fs : List (Frame P)} {store : Store}
    {ctl : Control P} {raw : WindowBoundary} (same : f.origin = g.origin)
    (localEvent : windowBoundary c m.store store x f (g :: fs) ctl = some raw) :
    ∃ b, (rowStamp c m store x f (g :: fs) ctl).boundary = some b ∧
      b.operation = raw.operation ∧ b.operands = raw.operands ∧ b.direct = raw.direct ∧ b.caller = g.act := by
  simp [rowStamp, localEvent, publishedWindow, same]

/-- Identify an access of the operation itself. A return forwarding
earlier changes has no matching application. The row index excludes
bindings, while the boundary follows all events of this row. -/
theorem row_operation_at (reach : Reaches c env (Machine.start c) m) (step : stepBy c env m s = some n)
    (look : m.strand? s = some x) {f g : Frame P} {fs : List (Frame P)} {store : Store}
    {evs : List RowEvent} {ctl : Control P} (ran : StepUses.Ran c m x f (g :: fs) store evs ctl)
    (same : f.origin = g.origin)
    (exit : (∃ vs, ctl = .ret vs) ∨ ∃ names releases next, ctl = .scopeExit names releases next)
    {op : WinOp} {names : List String} {direct : Bool} {operands : List Place}
    (entry : Code.windowEntry c f.point g.point = some (op, names, direct))
    (args : names.mapM (windowOperand m.store x f.act op) = some operands)
    (here : (RowEvent.accesses evs)[k]? = some a) :
    (stepAccesses m n)[k]? = some (s, (rowStamp c m store x f (g :: fs) ctl).access a) ∧
    ∃ b, (stepEvents m n)[evs.length]? = some { strand := s, origin := m.originOf s, kind := .window b } ∧
      b.operation = some op ∧ b.operands = operands ∧ b.direct = direct ∧ b.caller = g.act := by
  have app : windowApplication c m.store x f g = some (op, operands, direct) := by
    simp [windowApplication, entry, args]
  have localOp : ∃ raw, windowBoundary c m.store store x f (g :: fs) ctl = some raw ∧
      raw.operation = some op ∧ raw.operands = operands ∧ raw.direct = direct := by
    rcases exit with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [windowBoundary, same, guard, app]
  obtain ⟨raw, event, operation, places, mode⟩ := localOp
  obtain ⟨b, record, opEq, argsEq, directEq, caller⟩ := published_operation (m := m) same event
  obtain ⟨access, boundary⟩ := row_boundary_at reach step look ran record here
  exact ⟨access, b, boundary, opEq.trans operation, argsEq.trans places, directEq.trans mode, caller⟩

#print axioms row_operation_at

/-- A physical access retains its row index after attribution. -/
theorem row_listed (reach : Reaches c env (Machine.start c) m) (step : stepBy c env m s = some n)
    (look : m.strand? s = some x) {f : Frame P} {fs : List (Frame P)} {store : Store} {evs : List RowEvent}
    {ctl : Control P} (ran : StepUses.Ran c m x f fs store evs ctl) (here : (RowEvent.accesses evs)[k]? = some a) :
    (stepAccesses m n)[k]? = some (s, (rowStamp c m store x f fs ctl).access a) := by
  obtain ⟨later, batch⟩ := row_batch reach step look ran
  have found := stampedAccessAt batch here
  rw [StepWalk.found_id look] at found
  exact found

end
end Kernel.CallProof
