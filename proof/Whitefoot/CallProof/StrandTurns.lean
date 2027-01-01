module

public import Whitefoot.ConcurrencyProof.StepUses
public import Whitefoot.ConcurrencyProof.SerialPending
public import Whitefoot.RowCover
public import Whitefoot.CallProof.FrameMoves

/-! # What a step leaves a strand to write, join and release (#2158)

A return writes where the call named, a host's outcome where its call did, a
join where the start did, and an owed release where the scope exit or the
transfer did: each at a later step than the control that named the place
(`Control.callWrites`, `Control.ownPlaces`). `strand_turn` says what one step
makes of these places of a strand's record: a row leaves those its control names
beside those below (`RowTurn`), and any other step leaves some of what there was
(`LateTurn`). `RowPlaces.lean` follows them through an execution.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the statements of `RowCover.lean`.
-/

@[expose] public section


namespace Kernel.CallProof

variable {P : Type}

/-- Each result the strand numbered `i` of machine `n` will give goes to a place
the control names. -/
def Kid (ctl : Control P) (n : Machine P) (i : StrandId) : Prop :=
  ∀ z ∈ n.strands, z.id = i → ∀ d, z.resultTo = some d → d ∈ ctl.callWrites

/-- What a row that ends with control `ctl` in frame `f`, above `fs`, makes of
the strand's frames. -/
inductive RowFrames (new : ActId → Prop) (f : Frame P) (fs : List (Frame P)) (ctl : Control P) (n : Machine P) :
    List (Frame P) → Prop
  | goes (pt : P) (kids : List StrandId) (sub : ∀ i ∈ kids, i ∈ f.children ∨ Kid ctl n i) :
      RowFrames new f fs ctl n ({ f with point := pt, children := kids } :: fs)
  | called (g : Frame P) (pt : P) (act : new g.act) (dests : ∀ q ∈ g.dests, q ∈ ctl.callWrites)
      (none_ : g.children = []) (is : ∃ entry args dests resume, ctl = .call entry args dests resume) : RowFrames new f fs ctl n (g :: { f with point := pt } :: fs)
  | members (gs : List (Frame P)) (pt : P) (each : ∀ g ∈ gs, new g.act ∧ g.dests = [] ∧ g.children = [])
      (is : ∃ members cells next, ctl = .overlap members cells next) (first : ∀ g ∈ gs, g.act.2 = 0) :
      RowFrames new f fs ctl n (gs ++ { f with point := pt } :: fs)
  | returned (none_ : ctl.ownPlaces = []) : RowFrames new f fs ctl n fs
  | replaced (g : Frame P) (act : new g.act) (dests : g.dests = f.dests) (none_ : g.children = [])
      (is : ∃ entry args rel, ctl = .tail entry args rel) :
      RowFrames new f fs ctl n (g :: fs)

/-- A step that the control `ctl` of frame `f` leaves strand `x` to take: the
end of an object's life, to a place the control names if to any, or the release
of such a place or of a discarded result. -/
inductive Owed (x : Strand P) (f : Frame P) (ctl : Control P) : Pending → Prop
  | life (o : ObjId) : Owed x f ctl (.endOfLife o none)
  | given (o : ObjId) (q : Place) (mem : q ∈ ctl.ownPlaces) : Owed x f ctl (.endOfLife o (some (x.reached q)))
  | release (q : Place) (walk : Owned → List ObjId) (mem : q ∈ ctl.ownPlaces) :
      Owed x f ctl (.release (x.reached q) walk)
  | discarded (walk : Owned → List ObjId) : Owed x f ctl (.release (discardedResultPlace f.act) walk)
  | drop : Owed x f ctl (.drop f.act)

/-- What such a row makes of the strand's record, `took` being that it took the
permission to overlap the members of the site it is at. -/
structure RowTurn (new : ActId → Prop) (took : Prop) (x : Strand P) (f : Frame P) (fs : List (Frame P)) (ctl : Control P)
    (n : Machine P) (X : Strand P) : Prop where
  frames : RowFrames new f fs ctl n X.frames
  joins : ∀ ids cells k, X.mode = .joining ids cells k → (∃ g, X.frames = g :: fs ∧ g.act = f.act) ∧
    ∀ i ∈ ids, i ∈ f.children ∨ Kid ctl n i
  hosts : ∀ k d ts next v, X.mode = .host k d ts next v → (∃ g, X.frames = g :: fs ∧ g.act = f.act) ∧
    ∀ q ∈ d :: ts, q ∈ ctl.callWrites
  owed : ∀ p ∈ X.pending, Owed x f ctl p
  actor : X.pending ≠ [] → X.actor = some f.act
  drops : ∀ pre a post, X.pending = pre ++ .drop a :: post → post = []
  cells : ∀ ids cells k, X.mode = .joining ids cells k → cells = [] ∨ took ∧ ∃ members next, ctl = .overlap members cells next

/-- What a step that runs no row makes of the strand's record: the frames keep
their activations, the places to write are those there were, and so are those to
release but for what an object whose end the strand owed holds. -/
structure LateTurn (x X : Strand P) : Prop where
  frames : X.frames = x.frames ∨ ∃ f fs pt, x.frames = f :: fs ∧ X.frames = { f with point := pt } :: fs
  joins : ∀ ids cells k, X.mode = .joining ids cells k → x.mode = .joining ids cells k ∧ X.frames = x.frames
  hosts : ∀ k d ts next v, X.mode = .host k d ts next v →
    (∃ v', x.mode = .host k d ts next v') ∧ X.frames = x.frames
  owed : ∀ p ∈ X.pending, p ∈ x.pending ∨ (∃ o, p = .endOfLife o none) ∨
    ∃ (k : ObjKind) (o : ObjId) (walk : Owned → List ObjId), p = .release ⟨k.root o, []⟩ walk ∧
      .endOfLife o none ∈ x.pending
  drops : (∀ pre a post, x.pending = pre ++ .drop a :: post → post = []) →
    ∀ pre a post, X.pending = pre ++ .drop a :: post → post = []
  actor : (∀ pre a post, x.pending = pre ++ .drop a :: post → post = []) → X.pending = [] ∨ X.actor = x.actor

/-- A strand a step begins: it is no strand there was, and has one frame. -/
def NewStrand (new : ActId → Prop) (m : Machine P) (y : Strand P) : Prop :=
  ¬ Lineage.Reserved m y.id ∧ y.mode = .run ∧ y.pending = [] ∧
    ∃ g, y.frames = [g] ∧ g.dests = [] ∧ g.children = [] ∧ new g.act

/-! ## The strands of the machine a control leaves -/

theorem set_cases {xs : List (Strand P)} {X t : Strand P} (h : t ∈ Strands.setL xs X) :
    t = X ∨ (t ∈ xs ∧ t.id ≠ X.id) := by
  obtain ⟨z, hz, e⟩ := List.mem_map.mp h
  split at e
  · exact .inl e.symm
  · rename_i ne
    subst e
    exact .inr ⟨hz, by simpa using ne⟩

/-- The strands `startMembers` begins, and their numbers. -/
theorem members_new (y o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      (∀ t ∈ (startMembers m y o site cells r i entries).1.strands, t ∈ m.strands ∨
        (t.resultTo = none ∧ NewStrand (fun a => ¬ Lineage.Reserved m a.1) m t)) ∧
      ∀ z ∈ (startMembers m y o site cells r i entries).2, ¬ Lineage.Reserved m z
  | [], _, _ => ⟨fun _ h => .inl h, fun _ h => by cases h⟩
  | (entry, args) :: rest, m, i => by
    have grow : ∀ {z : StrandId}, Lineage.Reserved m z →
        Lineage.Reserved (startNext m y o site cells r i entry args) z := fun h =>
      FrameReach.grown (FrameReach.startNext_counts m y o site cells r i entry args) h
    have later := members_new y o site cells r rest (startNext m y o site cells r i entry args) (i + 1)
    constructor
    · intro t ht
      rw [startMembers_cons] at ht
      rcases later.1 t ht with old | ⟨to, no, mode, owes, g, e, d, k, fresh⟩
      · unfold startNext at old
        rw [Machine.emit_strands] at old
        rcases List.mem_append.mp old with old | new
        · exact .inl old
        · obtain rfl := List.mem_singleton.mp new
          exact .inr ⟨rfl, FrameReach.notReserved m o, rfl, rfl, _, rfl, rfl, rfl, FrameReach.notReserved m o⟩
      · exact .inr ⟨to, fun h => no (grow h), mode, owes, g, e, d, k, fun h => fresh (grow h)⟩
    · intro z hz
      have split : (startMembers m y o site cells r i ((entry, args) :: rest)).2 =
          (o ++ [(m.counts o).started]) ::
            (startMembers (startNext m y o site cells r i entry args) y o site cells r (i + 1) rest).2 := rfl
      rw [split] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact FrameReach.notReserved m o
      · exact fun h => later.2 z hz (grow h)

theorem inOrder_new (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      ∀ g ∈ (inOrderMembers m o site i entries).2, ¬ Lineage.Reserved m g.act.1 ∧ g.dests = [] ∧ g.children = []
  | [], _, _ => by simp [inOrderMembers]
  | (entry, args) :: rest, m, i => by
    intro g hg
    rw [inOrderMembers_cons] at hg
    rcases List.mem_cons.mp hg with rfl | later
    · exact ⟨FrameReach.notReserved m o, rfl, rfl⟩
    · obtain ⟨fresh, d, k⟩ := inOrder_new o site rest _ _ g later
      exact ⟨fun h => fresh (FrameReach.grown (FrameReach.inOrderNext_counts m o site i args) h), d, k⟩

/-- An in-order member starts at the first activation of its own origin. -/
theorem inOrder_first (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      ∀ g ∈ (inOrderMembers m o site i entries).2, g.act.2 = 0
  | [], _, _ => by simp [inOrderMembers]
  | (entry, args) :: rest, m, i => by
    intro g hg
    rw [inOrderMembers_cons] at hg
    rcases List.mem_cons.mp hg with rfl | later
    · rfl
    · exact inOrder_first o site rest _ _ g later

theorem end_owed {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle m s o r = .ok (n, ps)) : ∀ p ∈ ps, p = .endOfLife o none ∨ p = .endOfLife o r := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       intro p hp
       first
         | exact .inr (List.mem_singleton.mp hp)
         | exact .inl (List.mem_singleton.mp hp)
         | cases hp)

theorem complete_owed {s : StrandId} : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    completeStatement m s os = .ok (n, ps) → n.strands = m.strands ∧ ∀ p ∈ ps, ∃ o, p = .endOfLife o none
  | [], _, _, _, ok => by
    cases ok
    exact ⟨rfl, fun _ h => by cases h⟩
  | o :: os, m, n, ps, ok => by
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    obtain ⟨same, more⟩ := complete_owed rest
    refine ⟨?_, fun p hp => ?_⟩
    · rw [same, endHandle_strands first, Machine.emit_strands]
    · rcases List.mem_append.mp hp with hp | hp
      · rcases end_owed first p hp with e | e <;> exact ⟨_, e⟩
      · exact more p hp

theorem no_drop {ps : List Pending} (no : ∀ p ∈ ps, ∀ a, p ≠ .drop a) :
    ps.findSome? Pending.retires = none ∧ ∀ pre a post, ps = pre ++ .drop a :: post → post = [] := by
  constructor
  · rw [List.findSome?_eq_none_iff]
    intro p hp
    cases p with
    | drop a => exact absurd rfl (no _ hp a)
    | _ => rfl
  · intro pre a post e
    exact (no (Pending.drop a) (by rw [e]; simp) a rfl).elim

/-- A list of owed steps whose one drop is its last. -/
theorem last_drop {ps : List Pending} {a : ActId} (no : ∀ p ∈ ps, ∀ a, p ≠ .drop a) :
    (ps ++ [Pending.drop a]).findSome? Pending.retires = some a ∧
      ∀ pre a' post, ps ++ [Pending.drop a] = pre ++ .drop a' :: post → post = [] := by
  constructor
  · rw [List.findSome?_append, (no_drop no).1]
    rfl
  · intro pre a' post e
    rcases List.append_eq_append_iff.mp e with ⟨mid, left, right⟩ | ⟨mid, left, right⟩
    · cases mid with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at right
        exact right.2.symm
      | cons d mid => simp at right
    · cases mid with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at right
        exact right.2
      | cons d mid =>
        simp only [List.cons_append, List.cons.injEq] at right
        exact (no (Pending.drop a') (by rw [left]; simp [right.1]) a' rfl).elim

section
variable {C : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {new : ActId → Prop}

/-- What `strand_turn` says of the strands of a machine after a step: each is
one there was, the strand of record `x` turned, or new. -/
def Turns (new : ActId → Prop) (m n : Machine P) (x : Strand P) (turn : Strand P → Prop) : Prop :=
  (∀ y ∈ n.strands, y ∈ m.strands) ∨
    ∃ X, X.id = x.id ∧ X.redirect = x.redirect ∧ X.resultTo = x.resultTo ∧ turn X ∧
      ∀ y ∈ n.strands, y = X ∨ (y ∈ m.strands ∧ y.id ≠ x.id) ∨ NewStrand new m y

theorem control_turn {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff es : List Effect} (frames : st.frames = f :: fs) (run : st.mode = .run) (owes : st.pending = [])
    (here : st ∈ m.strands ∨ Lineage.Reserved m st.id)
    (known : ∀ y ∈ m.strands, Lineage.Reserved m y.id)
    (fresh : ∀ act, ¬ FrameStep.Allocated m act → new act)
    {took : Prop} (choose : env.overlap f.origin (m.counts f.origin).sites = true → took)
    (ok : applyControl env m st f fs ctl accs eff = .next n es) :
    Turns new m n st (RowTurn new took st f fs ctl n) := by
  have mine : Lineage.Reserved m st.id := here.elim (known st) id
  have next : new (f.origin, (m.counts f.origin).acts) := fresh _ fun al => Nat.lt_irrefl _ al.1
  have child : ∀ {g : ActId}, ¬ Lineage.Reserved m g.1 → new g := fun no => fresh _ fun al => no al.2
  have site : ∀ {z : StrandId}, Lineage.Reserved m z → Lineage.Reserved (m.setCounts f.origin
      { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) z := by
    intro z has
    refine FrameStep.reservedGrow has fun y => ?_
    rw [FrameStep.counts_ite]
    split
    · rename_i e
      rw [e]
      exact Nat.le_refl _
    · exact Nat.le_refl _
  have one : ∀ {X : Strand P}, n.strands = Strands.setL m.strands X → X.id = st.id → X.redirect = st.redirect →
      X.resultTo = st.resultTo → RowTurn new took st f fs ctl n X →
      Turns new m n st (RowTurn new took st f fs ctl n) := by
    intro X e i r t turn
    refine .inr ⟨X, i, r, t, turn, fun y hy => ?_⟩
    rw [e] at hy
    rcases set_cases hy with rfl | ⟨old, ne⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨old, by rwa [i] at ne⟩)
  -- A record that runs and owes nothing.
  have plain : ∀ {X : Strand P}, RowFrames new f fs ctl n X.frames → X.mode = .run → X.pending = [] →
      RowTurn new took st f fs ctl n X := by
    intro X hf hm hp
    refine ⟨hf, fun _ _ _ e => ?_, fun _ _ _ _ _ e => ?_, fun p hp' => ?_, fun no => absurd hp no, fun pre a post e => ?_,
      fun _ _ _ e => ?_⟩
    · rw [hm] at e
      cases e
    · rw [hm] at e
      cases e
    · rw [hp] at hp'
      cases hp'
    · rw [hp] at e
      simp at e
    · rw [hm] at e
      cases e
  have stays : ∀ {pt : P}, RowFrames new f fs ctl n ({ f with point := pt } :: fs) := fun {pt} =>
    .goes pt f.children fun _ mem => .inl mem
  -- One that owes steps, none of them a drop.
  have owing : ∀ {X : Strand P} {pt : P}, X.frames = { f with point := pt } :: fs → X.mode = .run →
      (∀ p ∈ X.pending, Owed st f ctl p ∧ ∀ a, p ≠ .drop a) → RowTurn new took st f fs ctl n X := by
    intro X pt hf hm hp
    obtain ⟨none_, last⟩ := no_drop fun p mem => (hp p mem).2
    refine ⟨by rw [hf]; exact stays, fun _ _ _ e => ?_, fun _ _ _ _ _ e => ?_, fun p mem => (hp p mem).1, fun _ => ?_,
      last, fun _ _ _ e => ?_⟩
    · rw [hm] at e
      cases e
    · rw [hm] at e
      cases e
    · unfold Strand.actor
      rw [none_, hf]
      rfl
    · rw [hm] at e
      cases e
  have joining : ∀ {X : Strand P} {ids : List StrandId} {cells : List Cell} {k : P} {kids : List StrandId},
      X.frames = { f with children := kids } :: fs → X.mode = .joining ids cells k → X.pending = [] →
      (∀ i ∈ kids, i ∈ f.children) → (∀ i ∈ ids, i ∈ f.children ∨ Kid ctl n i) →
      (cells = [] ∨ took ∧ ∃ members next, ctl = .overlap members cells next) → RowTurn new took st f fs ctl n X := by
    intro X ids cells k kids hf hm hp sub each chose
    refine ⟨?_, fun _ _ _ e => ?_, fun _ _ _ _ _ e => ?_, fun p hp' => ?_, fun no => absurd hp no, fun pre a post e => ?_,
      fun _ _ _ e => ?_⟩
    · rw [hf]
      exact .goes f.point kids fun i mem => .inl (sub i mem)
    · rw [hm] at e
      cases e
      exact ⟨⟨_, hf, rfl⟩, each⟩
    · rw [hm] at e
      cases e
    · rw [hp] at hp'
      cases hp'
    · rw [hp] at e
      simp at e
    · rw [hm] at e
      cases e
      exact chose
  cases ctl with
  | goto p => exact one (Strands.goto_strands ok) rfl rfl rfl (plain stays run owes)
  | call entry args dests resume =>
    exact one (Strands.call_strands ok) rfl rfl rfl
      (plain (.called _ resume next (fun _ mem => mem) rfl ⟨_, _, _, _, rfl⟩) run owes)
  | ret results =>
    rcases Strands.ret_strands ok with same | ⟨rfl, _, _, e⟩ | ⟨rfl, _, _, e⟩ | ⟨g, rest, rfl, e⟩
    · exact .inl fun y hy => by rwa [same] at hy
    · exact one e rfl rfl rfl (plain (.returned rfl) run owes)
    · refine one e rfl rfl rfl ⟨.returned rfl, fun _ _ _ e => ?_, fun _ _ _ _ _ e => ?_, ?_, fun _ => rfl, ?_, fun _ _ _ e => ?_⟩
      · rw [show _ = Mode.run from run] at e
        cases e
      · rw [show _ = Mode.run from run] at e
        cases e
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact .discarded _
        · exact .drop
      · exact (last_drop (ps := [.release (discardedResultPlace f.act) _]) (a := f.act) fun p hp a e => by
          rw [List.mem_singleton.mp hp] at e
          cases e).2
      · rw [show _ = Mode.run from run] at e
        cases e
    · exact one e rfl rfl rfl (plain (.returned rfl) run owes)
  | tail entry args rel =>
    have each : ∀ p ∈ st.pending ++ (rel.map fun x => (st.reached x.1, x.2)).map (fun x => Pending.release x.1 x.2),
        Owed st f (.tail entry args rel) p ∧ ∀ a, p ≠ .drop a := by
      intro p hp
      rw [owes, List.nil_append] at hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact ⟨.release z.1 z.2 (List.mem_map.mpr ⟨z, hz, rfl⟩), fun _ e => by cases e⟩
    obtain ⟨first, last⟩ := last_drop (a := f.act) fun p mem => (each p mem).2
    refine one (Strands.tail_strands ok) rfl rfl rfl
      ⟨.replaced _ next rfl rfl ⟨_, _, _, rfl⟩, fun _ _ _ e => ?_, fun _ _ _ _ _ e => ?_, ?_, fun _ => ?_, last,
        fun _ _ _ e => ?_⟩
    · rw [show _ = Mode.run from run] at e
      cases e
    · rw [show _ = Mode.run from run] at e
      cases e
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact (each p hp).1
      · rw [List.mem_singleton.mp hp]
        exact .drop
    · unfold Strand.actor
      rw [show List.findSome? Pending.retires _ = some f.act from first]
      rfl
    · rw [show _ = Mode.run from run] at e
      cases e
  | start entry args dest next' walk =>
    obtain ⟨S, e, id, hf, to, mode, _⟩ := Strands.start_strands ok
    have no : ¬ Lineage.Reserved m S.id := by
      rw [id]
      exact FrameReach.notReserved m f.origin
    have owesS : S.pending = [] := by
      have ok := ok
      simp only [applyControl] at ok
      cases ok
      have mem : S ∈ Strands.setL (m.strands ++ [S])
          { st with frames := { f with point := next', children := f.children ++ [S.id] } :: fs } := by
        refine List.mem_map.mpr ⟨S, List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_⟩
        rw [ite_eq_right]
        intro same
        have same : S.id = st.id := by simpa using same
        exact no (same ▸ mine)
      rw [← e] at mem
      rcases CleanupReached.mem_set mem with same | ⟨old, _⟩
      · rw [same]
        exact owes
      · rw [Machine.emit_strands] at old
        rcases List.mem_append.mp old with old | new
        · exact absurd (known S old) no
        · rw [List.mem_singleton.mp new]
    have cases_ : ∀ y ∈ n.strands, y = { st with
        frames := { f with point := next', children := f.children ++ [S.id] } :: fs } ∨
          (y ∈ m.strands ∧ y.id ≠ st.id) ∨ y = S := by
      intro y hy
      rw [e] at hy
      rcases set_cases hy with rfl | ⟨old, ne⟩
      · exact .inl rfl
      · rcases List.mem_append.mp old with old | born
        · exact .inr (.inl ⟨old, ne⟩)
        · exact .inr (.inr (List.mem_singleton.mp born))
    refine .inr ⟨{ st with frames := { f with point := next', children := f.children ++ [S.id] } :: fs }, rfl, rfl, rfl,
      plain (.goes next' (f.children ++ [S.id]) fun i mem => ?_) run owes, fun y hy => ?_⟩
    · rcases List.mem_append.mp mem with old | born
      · exact .inl old
      · refine .inr fun z hz same d to' => ?_
        rw [List.mem_singleton.mp born] at same
        rcases cases_ z hz with rfl | ⟨old, _⟩ | rfl
        · exact absurd (same ▸ mine) no
        · exact absurd (same ▸ known z old) no
        · rw [to] at to'
          rw [to']
          exact List.mem_singleton.mpr rfl
    · rcases cases_ y hy with rfl | old | rfl
      · exact .inl rfl
      · exact .inr (.inl old)
      · exact .inr (.inr ⟨no, mode, owesS, _, hf, rfl, rfl, child no⟩)
  | join k =>
    exact one (Strands.join_strands ok) rfl rfl rfl
      (joining rfl rfl owes (fun _ mem => by cases mem) (fun _ mem => .inl mem) (.inl rfl))
  | joinOne dest k =>
    obtain ⟨i, _, mem, _, _, e⟩ := Strands.joinOne_strands ok
    refine one e rfl rfl rfl (joining rfl rfl owes (fun _ mem => (List.mem_filter.mp mem).1) (fun j hj => .inl ?_)
      (.inl rfl))
    rw [List.mem_singleton.mp hj]
    exact mem
  | overlap members cells k =>
    cases choice : env.overlap f.origin (m.counts f.origin).sites with
    | false =>
      refine one (ReplaySteps.inOrder_strands choice ok) rfl rfl rfl (plain (.members _ k (fun g hg => ?_) ⟨_, _, _, rfl⟩
        (inOrder_first _ _ _ _ _)) run owes)
      obtain ⟨no, d, none_⟩ := inOrder_new _ _ _ _ _ g hg
      exact ⟨child fun h => no (site h), d, none_⟩
    | true =>
      simp only [applyControl, choice, ↓reduceIte] at ok
      cases ok
      have all := members_new st.id f.origin (m.counts f.origin).sites cells st.reach members
        (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) 0
      refine .inr ⟨{ st with
          mode := .joining (startMembers (m.setCounts f.origin
            { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) st.id f.origin (m.counts f.origin).sites
            cells st.reach 0 members).2 cells k }, rfl, rfl, rfl, joining (kids := f.children) frames rfl owes (fun _ mem => mem)
          (fun i hi => .inr fun z hz same d to => ?_) (.inr ⟨choose choice, _, _, rfl⟩), fun y hy => ?_⟩
      · have no := all.2 i hi
        rcases CleanupReached.mem_set hz with rfl | ⟨old, _⟩
        · exact absurd (site (same ▸ mine)) no
        · rcases all.1 z old with old | ⟨none_, _⟩
          · exact absurd (site (same ▸ known z old)) no
          · rw [none_] at to
            cases to
      · rcases CleanupReached.mem_set hy with rfl | ⟨old, ne⟩
        · exact .inl rfl
        · rcases all.1 y old with old | ⟨_, no, mode, owesY, g, hf, d, none_, act⟩
          · exact .inr (.inl ⟨old, ne⟩)
          · exact .inr (.inr ⟨fun h => no (site h), mode, owesY, g, hf, d, none_, child fun h => act (site h)⟩)
  | create kind walk value dest p =>
    exact one (Strands.ctlCreate_strands ok) rfl rfl rfl (plain stays run owes)
  | share o dest p => exact one (Strands.ctlShare_strands ok) rfl rfl rfl (plain stays run owes)
  | close handle dest p =>
    obtain ⟨m', pend, done, e⟩ := ReplaySteps.close_strands ok
    refine one e rfl rfl rfl (owing rfl run fun p hp => ?_)
    simp only [Kernel.close] at done
    split at done <;> try contradiction
    rw [owes] at hp
    simp only [List.append_nil] at hp
    rcases end_owed done p hp with rfl | rfl
    · exact ⟨.life _, fun _ e => by cases e⟩
    · exact ⟨.given _ dest (by simp [Control.ownPlaces]), fun _ e => by cases e⟩
  | scopeExit ends rel p =>
    simp only [applyControl] at ok
    split at ok <;> try contradiction
    cases ok
    refine .inr ⟨{ st with
        frames := { f with point := p } :: fs
        pending := st.pending ++ (rel.map fun x => (st.reached x.1, x.2)).map fun x => Pending.release x.1 x.2 },
      rfl, rfl, rfl, owing (pt := p) rfl run fun q hq => ?_, fun y hy => ?_⟩
    · dsimp only at hq
      rw [owes, List.nil_append] at hq
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact ⟨.release z.1 z.2 (List.mem_map.mpr ⟨z, hz, rfl⟩), fun _ e => by cases e⟩
    · rcases CleanupReached.mem_set hy with rfl | ⟨old, ne⟩
      · exact .inl rfl
      · refine .inr (.inl ⟨?_, ne⟩)
        split at old
        · exact old
        · rwa [Machine.emit_strands] at old
  | atomicBegin target header k =>
    obtain ⟨_, e⟩ := Strands.ctlAtomicBegin_strands ok
    refine one e rfl rfl rfl ⟨?_, fun _ _ _ e => (by cases e), fun _ _ _ _ _ e => (by cases e), fun p hp => ?_,
      fun no => absurd owes no, fun pre a post e => ?_, fun _ _ _ e => (by cases e)⟩
    · show RowFrames _ _ _ _ _ st.frames
      rw [frames]
      exact .goes f.point f.children fun _ mem => .inl mem
    · rw [show _ = [] from owes] at hp
      cases hp
    · rw [show _ = [] from owes] at e
      simp at e
  | atomicEnd p =>
    simp only [applyControl] at ok
    split at ok <;> try contradiction
    rename_i u pend done
    cases ok
    obtain ⟨same, each⟩ := complete_owed done
    refine .inr ⟨{ st with
        holding := []
        readOnly := false
        frames := { f with point := p } :: fs
        pending := pend ++ st.pending }, rfl, rfl, rfl, owing (pt := p) rfl run fun q hq => ?_, fun y hy => ?_⟩
    · dsimp only at hq
      rw [owes, List.append_nil] at hq
      obtain ⟨o, rfl⟩ := each q hq
      exact ⟨.life o, fun _ e => by cases e⟩
    · rcases CleanupReached.mem_set hy with rfl | ⟨old, ne⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨by rwa [same] at old, ne⟩)
  | host fn args waits dest writes p =>
    cases waits with
    | false => exact one (ReplaySteps.hostNow_strands rfl ok) rfl rfl rfl (plain stays run owes)
    | true =>
      simp only [applyControl, ↓reduceIte] at ok
      split at ok
      · cases ok
      · cases ok
        refine .inr ⟨{ st with
            frames := { f with point := p } :: fs
            mode := .host (m.counts f.origin).hostCalls dest writes p none }, rfl, rfl, rfl, ⟨.goes p f.children fun _ mem => .inl mem, fun _ _ _ e => (by cases e),
          fun _ _ _ _ _ e => ?_, fun q hq => ?_, fun no => absurd owes no, fun pre a post e => ?_,
          fun _ _ _ e => (by cases e)⟩, fun y hy => ?_⟩
        · cases e
          exact ⟨⟨_, rfl, rfl⟩, fun _ mem => mem⟩
        · rw [show _ = [] from owes] at hq
          cases hq
        · rw [show _ = [] from owes] at e
          simp at e
        · rcases CleanupReached.mem_set hy with rfl | ⟨old, ne⟩
          · exact .inl rfl
          · rw [Machine.emit_strands, Strands.setCounts_strands] at old
            exact .inr (.inl ⟨old, ne⟩)
  | input dest p => exact one (ReplaySteps.input_strands ok) rfl rfl rfl (plain stays run owes)
  | endExecution fn args status dest =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · cases ok
      refine .inl fun y hy => ?_
      rwa [Strands.setCounts_strands, Machine.emit_strands] at hy

/-! ## The steps that run no row -/

theorem late_still {x X : Strand P} (frames : X.frames = x.frames) (owed : X.pending = x.pending)
    (joins : ∀ ids cells k, X.mode = .joining ids cells k → x.mode = .joining ids cells k)
    (hosts : ∀ k d ts next v, X.mode = .host k d ts next v → ∃ v', x.mode = .host k d ts next v') : LateTurn x X := by
  refine ⟨.inl frames, fun _ _ _ e => ⟨joins _ _ _ e, frames⟩, fun _ _ _ _ _ e => ⟨hosts _ _ _ _ _ e, frames⟩,
    fun p hp => .inl (owed ▸ hp), fun last => by rw [owed]; exact last, fun _ => .inr ?_⟩
  unfold Strand.actor
  rw [frames, owed]

theorem late_leaves {x st : Strand P} {k : P} (frames : st.frames = x.frames) (mode : st.mode = .run)
    (owes : st.pending = []) : LateTurn x (st.goto k) := by
  have same : (st.goto k).pending = [] ∧ (st.goto k).mode = .run ∧
      ((st.goto k).frames = x.frames ∨ ∃ f fs pt, x.frames = f :: fs ∧ (st.goto k).frames = { f with point := pt } :: fs) := by
    unfold Strand.goto
    split
    · rename_i g rest e
      exact ⟨owes, mode, .inr ⟨g, rest, k, frames ▸ e, rfl⟩⟩
    · exact ⟨owes, mode, .inl frames⟩
  obtain ⟨p, m, f⟩ := same
  refine ⟨f, fun _ _ _ e => ?_, fun _ _ _ _ _ e => ?_, fun q hq => ?_, fun _ pre a post e => ?_, fun _ => .inl p⟩
  · rw [m] at e
    cases e
  · rw [m] at e
    cases e
  · rw [p] at hq
    cases hq
  · rw [p] at e
    simp at e

theorem goto_same (st : Strand P) (k : P) :
    (st.goto k).id = st.id ∧ (st.goto k).redirect = st.redirect ∧ (st.goto k).resultTo = st.resultTo := by
  unfold Strand.goto
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem life_owed {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endOfLife m s o r = .ok (n, ps)) : n.strands = m.strands ∧
      ∀ p ∈ ps, r = none ∧ ∃ (k : ObjKind) (walk : Owned → List ObjId), p = .release ⟨k.root o, []⟩ walk := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob _
  split at ok <;> try contradiction
  cases r with
  | none =>
    simp only at ok
    split at ok <;> try contradiction
    cases ok
    refine ⟨by rw [Machine.emit_strands]; rfl, fun p hp => ?_⟩
    rw [List.mem_singleton.mp hp]
    exact ⟨rfl, ob.kind, _, rfl⟩
  | some r =>
    simp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    refine ⟨?_, fun _ hp => by cases hp⟩
    rw [Machine.emit_strands]
    show ((m.setObj o _).emit s _).strands = m.strands
    rw [Machine.emit_strands]
    rfl

/-- A step the strand owes. -/
theorem owed_turn {x st : Strand P} {p : Pending} {rest : List Pending} {es : List Effect} (owes : x.pending = p :: rest)
    (id : st.id = x.id) (redirect : st.redirect = x.redirect) (to : st.resultTo = x.resultTo)
    (frames : st.frames = x.frames) (mode : st.mode = x.mode) (pending : st.pending = rest)
    (raw : pendingStep m st p = .next n es) : Turns new m n x (LateTurn x) := by
  -- The steps that take the place of `p`, none of them a drop.
  have goes : ∀ {u : Machine P} {pend : List Pending}, u.strands = m.strands → (∀ a, p ≠ .drop a) →
      (∀ q ∈ pend, (∃ o, q = .endOfLife o none) ∨
        ∃ (k : ObjKind) (o : ObjId) (walk : Owned → List ObjId), q = .release ⟨k.root o, []⟩ walk ∧
          .endOfLife o none ∈ x.pending) →
      n = u.setStrand { st with pending := pend ++ st.pending } → Turns new m n x (LateTurn x) := by
    intro u pend same no each e
    subst e
    have none_ : ∀ q ∈ pend, ∀ a, q ≠ .drop a := by
      rintro q hq a rfl
      rcases each _ hq with ⟨_, e⟩ | ⟨_, _, _, e, _⟩ <;> cases e
    refine .inr ⟨{ st with pending := pend ++ st.pending }, id, redirect, to,
      ⟨.inl frames, fun _ _ _ e => ⟨mode ▸ e, frames⟩, fun _ _ _ _ v e => ⟨⟨v, mode ▸ e⟩, frames⟩, fun q hq => ?_,
        fun last pre a post e => ?_, fun _ => .inr ?_⟩, fun y hy => ?_⟩
    · rcases List.mem_append.mp hq with hq | hq
      · exact .inr (each q hq)
      · rw [pending] at hq
        exact .inl (by rw [owes]; exact List.mem_cons_of_mem _ hq)
    · have e : pend ++ st.pending = pre ++ .drop a :: post := e
      rcases List.append_eq_append_iff.mp e with ⟨mid, left, right⟩ | ⟨mid, left, right⟩
      · refine last (p :: mid) a post ?_
        rw [owes, ← pending, right]
        rfl
      · cases mid with
        | nil =>
          refine last [p] a post ?_
          rw [owes, ← pending]
          simp only [List.nil_append] at right
          rw [← right]
          rfl
        | cons d mid =>
          simp only [List.cons_append, List.cons.injEq] at right
          exact (none_ (Pending.drop a) (by rw [left]; simp [right.1]) a rfl).elim
    · unfold Strand.actor
      show (List.findSome? Pending.retires (pend ++ st.pending)).or (st.frames.head?.map _) = _
      rw [List.findSome?_append, (no_drop none_).1, pending, owes, frames]
      cases p with
      | drop a => exact absurd rfl (no a)
      | _ => rfl
    · rcases CleanupReached.mem_set hy with rfl | ⟨old, ne⟩
      · exact .inl rfl
      · rw [same] at old
        exact .inr (.inl ⟨old, id ▸ ne⟩)
  cases p with
  | release p walk =>
    simp only [pendingStep] at raw
    split at raw <;> try contradiction
    rename_i done
    cases raw
    obtain ⟨same, each⟩ := SerialOwedStep.release_strands done
    exact goes same (fun _ e => by cases e) (fun q hq => .inl (each q hq)) rfl
  | endOfLife o r =>
    simp only [pendingStep] at raw
    split at raw <;> try contradiction
    rename_i done
    cases raw
    obtain ⟨same, each⟩ := life_owed done
    refine goes same (fun _ e => by cases e) (fun q hq => ?_) rfl
    obtain ⟨rfl, k, walk, e⟩ := each q hq
    exact .inr ⟨k, o, walk, e, by rw [owes]; exact List.mem_cons_self⟩
  | drop act =>
    simp only [pendingStep] at raw
    split at raw
    · cases raw
    · cases raw
      refine .inr ⟨{ st with completed := st.completed || (st.frames.isEmpty && st.pending.isEmpty) }, id, redirect, to,
        ⟨.inl frames, fun _ _ _ e => ⟨mode ▸ e, frames⟩, fun _ _ _ _ v e => ⟨⟨v, mode ▸ e⟩, frames⟩, fun q hq => ?_,
          fun last pre a post e => ?_, fun last => .inl ?_⟩, fun y hy => ?_⟩
      · have hq : q ∈ st.pending := hq
        rw [pending] at hq
        exact .inl (by rw [owes]; exact List.mem_cons_of_mem _ hq)
      · have e : st.pending = pre ++ .drop a :: post := e
        refine last (.drop act :: pre) a post ?_
        rw [owes, ← pending, e]
        rfl
      · show st.pending = []
        rw [pending]
        exact last [] act rest owes
      · rcases CleanupReached.mem_set hy with rfl | ⟨old, ne⟩
        · exact .inl rfl
        · refine .inr (.inl ⟨?_, id ▸ ne⟩)
          have old : y ∈ (m.emit st.id (activationEnd m act)).strands := old
          rwa [Machine.emit_strands] at old

/-! ## One step -/

/-- What a step of the strand of record `x` at `m` makes of its record: a row's
control says it, or the step runs no row. -/
def StrandTurn (c : C) (new : ActId → Prop) (took : Frame P → Prop) (m : Machine P) (x : Strand P) (n : Machine P) (X : Strand P) : Prop :=
  (∃ f fs store evs ctl, StepUses.Ran c m x f fs store evs ctl ∧ RowTurn new (took f) x f fs ctl n X) ∨ LateTurn x X

/-- The execution takes the permission to overlap the members of the site that
frame `f` reaches next. -/
def Took (env : Env) (m : Machine P) (f : Frame P) : Prop := env.overlap f.origin (m.counts f.origin).sites = true

theorem RowTurn.same {took : Prop} {u : Machine P} {x X : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
    (h : RowTurn new took x f fs ctl u X) (e : n.strands = u.strands) : RowTurn new took x f fs ctl n X := by
  have kid : ∀ {i}, Kid ctl u i → Kid ctl n i := fun k z hz => k z (e ▸ hz)
  have moved : ∀ {L}, RowFrames new f fs ctl u L → RowFrames new f fs ctl n L := by
    intro L h
    cases h with
    | goes pt kids sub => exact .goes pt kids fun i mem => (sub i mem).imp id kid
    | called g pt act dests none_ is => exact .called g pt act dests none_ is
    | members gs pt each is first => exact .members gs pt each is first
    | returned none_ => exact .returned none_
    | replaced g act dests none_ is => exact .replaced g act dests none_ is
  exact ⟨moved h.frames, fun ids cells k mode => ⟨(h.joins ids cells k mode).1, fun i mem => ((h.joins ids cells k mode).2 i mem).imp id kid⟩,
    h.hosts, h.owed, h.actor, h.drops, h.cells⟩

theorem StrandTurn.same {took : Frame P → Prop} {m u : Machine P} {x X : Strand P}
    (h : StrandTurn c new took m x u X)
    (e : n.strands = u.strands) : StrandTurn c new took m x n X :=
  h.imp (fun ⟨f, fs, store, evs, ctl, ran, turn⟩ => ⟨f, fs, store, evs, ctl, ran, turn.same e⟩) id

theorem Turns.mono {x : Strand P} {A B : Strand P → Prop} (h : Turns new m n x A) (imp : ∀ X, A X → B X) :
    Turns new m n x B := by
  rcases h with same | ⟨X, i, r, t, turn, all⟩
  · exact .inl same
  · exact .inr ⟨X, i, r, t, imp X turn, all⟩

theorem set_turn {x X : Strand P} {turn : Strand P → Prop} (e : n.strands = Strands.setL m.strands X)
    (i : X.id = x.id) (r : X.redirect = x.redirect) (t : X.resultTo = x.resultTo) (turn_ : turn X) :
    Turns new m n x turn := by
  refine .inr ⟨X, i, r, t, turn_, fun y hy => ?_⟩
  rw [e] at hy
  rcases set_cases hy with rfl | ⟨old, ne⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨old, i ▸ ne⟩)

/-- A late turn processes an existing queue or continues a waiting mode.
Only an atomic guard can leave another guard to evaluate. -/
def Continuing (x X : Strand P) : Prop :=
  x.pending ≠ [] ∨ (x.mode ≠ .run ∧ X.pending = [] ∧
    ∀ o hd seen next, X.mode = .atomic o hd seen next → ∃ prior, x.mode = .atomic o hd prior next)

private theorem continuing_leave {x st : Strand P} {pt : P} (wait : x.mode ≠ .run)
    (run : st.mode = .run) (empty : st.pending = []) : Continuing x (st.goto pt) := by
  right
  refine ⟨wait, ?_, ?_⟩
  · unfold Strand.goto
    split <;> exact empty
  · intro _ _ _ _ eq
    unfold Strand.goto at eq
    split at eq <;> change st.mode = _ at eq <;> rw [run] at eq <;> cases eq

def Detail (c : C) (env : Env) (m : Machine P) (x : Strand P) (n : Machine P) (X : Strand P) : Prop :=
  (∃ f fs store evs ctl, StepUses.Ran c m x f fs store evs ctl ∧
    RowTurn (fun a => ¬ FrameStep.Allocated m a) (Took env m f) x f fs ctl n X) ∨
    LateTurn x X ∧ Continuing x X

theorem strand_detail {s : StrandId} {x : Strand P} {es : List Effect} (inv : FrameStep.Inv m) (here : m.strand? s = some x)
    (ok : stepStrand c env m s = .next n es) :
    Turns (fun a => ¬ FrameStep.Allocated m a) m n x
        (Detail c env m x n) := by
  obtain ⟨going, ⟨x', here', live⟩, room⟩ := stepStrand_next_shape ok
  obtain rfl := Option.some.inj (here.symm.trans here')
  cases owes : x.pending with
  | cons p rest =>
    rw [stepStrand_pending going here live room owes] at ok
    exact (owed_turn (st := { x with steps := x.steps + 1, pending := rest }) owes rfl rfl rfl rfl rfl rfl ok).mono fun _ h =>
      .inr ⟨h, .inl (by simp [owes])⟩
  | nil =>
    cases mode : x.mode with
    | run =>
      rw [stepStrand_row going here live room owes mode] at ok
      unfold rowStep at ok
      split at ok
      · cases ok
      rename_i f fs frames
      split at ok
      · cases ok
      rename_i store evs ctl row
      have ran : StepUses.Ran c m x f fs store evs ctl := ⟨owes, mode, frames, row⟩
      dsimp only at ok
      have counts : ∀ o, ((({ m with store } : Machine P).emit x.id (evs.map RowEvent.toEvKind)).noteClaims
          (RowEvent.accesses evs)).counts o = m.counts o := fun o => by
        (rw [Strands.noteClaims_counts, StepWalk.counts_emit]) <;> rfl
      have strands : ((({ m with store } : Machine P).emit x.id (evs.map RowEvent.toEvKind)).noteClaims
          (RowEvent.accesses evs)).strands = m.strands := by
        (rw [Machine.noteClaims_strands, Machine.emit_strands]) <;> rfl
      have same : ∀ {z : StrandId}, Lineage.Reserved ((({ m with store } : Machine P).emit x.id
          (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs)) z ↔ Lineage.Reserved m z :=
        ⟨fun h => FrameStep.reservedGrow h fun y => Nat.le_of_eq (by rw [counts]),
          fun h => FrameStep.reservedGrow h fun y => Nat.le_of_eq (by rw [counts])⟩
      have mem := List.mem_of_find?_eq_some here
      have base := control_turn (new := fun a => ¬ FrameStep.Allocated m a)
        (st := { x with steps := x.steps + 1 }) frames mode owes (.inr (same.mpr (inv.ids x mem)))
        (fun y hy => same.mpr (inv.ids y (strands ▸ hy))) (fun act no al => no ⟨by rw [counts]; exact al.1, same.mpr al.2⟩)
        (took := Took env m f) (fun took => show env.overlap f.origin (m.counts f.origin).sites = true by rwa [counts] at took) ok
      rcases base with keep | ⟨X, i, r, t, turn, all⟩
      · exact .inl fun y hy => strands ▸ keep y hy
      · refine .inr ⟨X, i, r, t, .inl ⟨f, fs, store, evs, ctl, ran, ?_⟩, fun y hy => ?_⟩
        · refine ⟨turn.frames, turn.joins, turn.hosts, fun p hp => ?_, turn.actor, turn.drops, turn.cells⟩
          cases turn.owed p hp with
          | life o => exact .life o
          | given o q mem => exact .given o q mem
          | release q walk mem => exact .release q walk mem
          | discarded walk => exact .discarded walk
          | drop => exact .drop
        · rcases all y hy with rfl | ⟨old, ne⟩ | ⟨no, rest'⟩
          · exact .inl rfl
          · exact .inr (.inl ⟨strands ▸ old, ne⟩)
          · exact .inr (.inr ⟨fun h => no (same.mpr h), rest'⟩)
    | joining ids cells next =>
      have e := ReplaySteps.joining_strands going here live room owes mode ok
      have g := goto_same { x with steps := x.steps + 1, mode := Mode.run } next
      exact set_turn e g.1 g.2.1 g.2.2 (.inr ⟨late_leaves rfl rfl owes,
        continuing_leave (by rw [mode]; intro eq; cases eq) rfl owes⟩)
    | host k dest writes next produced =>
      have e := ReplaySteps.resume_strands going here live room owes mode ok
      have g := goto_same { x with steps := x.steps + 1, mode := Mode.run } next
      exact set_turn e g.1 g.2.1 g.2.2 (.inr ⟨late_leaves rfl rfl owes,
        continuing_leave (by rw [mode]; intro eq; cases eq) rfl owes⟩)
    | atomic o h seen next =>
      unfold stepStrand at ok
      simp only [going, here, room, live, owes, mode, Bool.false_eq_true, ↓reduceIte] at ok
      simp only [atomicStep] at ok
      have waits : ∀ {u : Machine P} {seen' : List (Held × Nat)}, u.strands = m.strands →
          n = u.setStrand { x with
            steps := x.steps + 1
            completed := false
            pending := []
            mode := .atomic o h seen' next } →
          Turns (fun a => ¬ FrameStep.Allocated m a) m n x
        (Detail c env m x n) := by
        intro u seen' same e
        subst e
        refine set_turn (X := { x with
            steps := x.steps + 1
            completed := false
            pending := []
            mode := .atomic o h seen' next }) (by rw [Strands.setStrand_strands, same]) rfl rfl rfl
          (.inr ⟨late_still rfl owes.symm (fun _ _ _ e => by cases e) (fun _ _ _ _ _ e => by cases e),
            .inr ⟨(by rw [mode]; intro eq; cases eq), rfl, ?_⟩⟩)
        · intro _ _ _ _ eq
          cases eq
          exact ⟨_, mode⟩
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact waits (Machine.emit_strands _ _ _) rfl)
        | (cases ok; exact waits rfl rfl)
        | (cases ok
           have g := goto_same { x with
             steps := x.steps + 1
             completed := false
             pending := []
             mode := Mode.run
             holding := h.held o
             readOnly := h.readOnly } next
           exact set_turn (by rw [Strands.setStrand_strands, Machine.emit_strands]) g.1 g.2.1 g.2.2
             (.inr ⟨late_leaves rfl rfl rfl,
               continuing_leave (by rw [mode]; intro eq; cases eq) rfl rfl⟩))

theorem strand_turn {s : StrandId} {x : Strand P} {es : List Effect} (inv : FrameStep.Inv m) (here : m.strand? s = some x)
    (ok : stepStrand c env m s = .next n es) :
    Turns (fun a => ¬ FrameStep.Allocated m a) m n x
        (StrandTurn c (fun a => ¬ FrameStep.Allocated m a) (Took env m) m x n) := by
  refine (strand_detail inv here ok).mono ?_
  intro X h
  exact h.imp id And.left

/-- Every step of an execution: it keeps every strand's record, or changes that
of the strand it concerns and begins strands. -/
theorem step_turn {src : StepSource} (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) :
    (∀ y ∈ n.strands, y ∈ m.strands) ∨ ∃ x, m.strand? src.concerns = some x ∧
      Turns (fun a => ¬ FrameStep.Allocated m a) m n x
        (StrandTurn c (fun a => ¬ FrameStep.Allocated m a) (Took env m) m x n) := by
  cases src with
  | strand s =>
    obtain ⟨u, es, raw⟩ := stepBy_next (step : stepBy c env m s = some n)
    have eqn : n = commit u es := ReplaySteps.commitOf step raw
    obtain ⟨_, ⟨x, here, _⟩, _⟩ := stepStrand_next_shape raw
    subst eqn
    refine .inr ⟨x, here, ?_⟩
    rcases strand_turn (FrameStep.inv_reaches reach (FrameStep.inv_start c)) here raw with same | ⟨X, i, r, t, turn, all⟩
    · exact .inl same
    · exact .inr ⟨X, i, r, t, turn.same rfl, all⟩
  | host s =>
    refine .inr ?_
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i x here
    split at step <;> try contradiction
    rename_i k dest targets next mode
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rename_i u made
    cases step
    have same : u.strands = m.strands := by
      simp only [produce] at made
      generalize hpairs : writePairs _ _ _ _ = result at made
      cases result with
      | error => cases made
      | ok u' =>
        cases made
        show u'.strands = m.strands
        rw [writePairs_strands hpairs, Machine.emit_strands]
    refine ⟨x, here, set_turn (X := { x with mode := .host k dest targets next (some (env.inputs.hostOutcome x.origin k)) }) ?_ rfl rfl rfl
      (.inr (late_still rfl rfl (fun _ _ _ e => (by cases e)) fun _ _ _ _ _ e => ?_))⟩
    · show (u.setStrand _).strands = _
      rw [Strands.setStrand_strands, same]
    · cases e
      exact ⟨_, mode⟩
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact .inl fun _ h => h

end
end Kernel.CallProof
