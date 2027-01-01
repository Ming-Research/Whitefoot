module

public import Whitefoot.TypingProof
public import Whitefoot.WalkPrefix

/-! # Following a walk through the operands of a row -/

@[expose] public section


namespace Kernel.RowProgress

variable {T P I A B : Type} {tc : TypeCells T}

/-- The final list of sites is fixed even when a walk ends early. -/
class Journal (T : Type) where
  sites : List KeySite

variable [Journal T]

def Listed (s : WalkState T) := s.sites <+: Journal.sites T
def Bounded (post : A → WalkState T → Prop) := ∀ a t, post a t → Listed t

/-- A postcondition on a walk is needed only on a successful return. -/
def Check (w : Walk T A) (s : WalkState T) (post : A → WalkState T → Prop) : Prop :=
  match (ExceptT.run w).run s with
  | (.ok a, s') => post a s'
  | (.error why, t) => why = .stops ∧ Listed t

theorem bind (w : Walk T A) (k : A → Walk T B) (s : WalkState T) (post : B → WalkState T → Prop) :
    Check (w >>= k) s post ↔ Check w s (fun a t => Check (k a) t post) := by
  have eq : (ExceptT.run (w >>= k)).run s =
      match (ExceptT.run w).run s with
      | (.ok a, t) => (ExceptT.run (k a)).run t
      | (.error e, t) => (.error e, t) := by
    simp only [ExceptT.run_bind, StateT.run_bind]
    cases (ExceptT.run w).run s with
    | mk res t => cases res <;> rfl
  unfold Check
  rw [eq]
  cases (ExceptT.run w).run s with
  | mk res t => cases res <;> rfl

theorem pureCheck (a : A) (s : WalkState T) (post : A → WalkState T → Prop) :
    Check (pure a) s post ↔ post a s := Iff.rfl

theorem outside (why : String) (s : WalkState T) (post : A → WalkState T → Prop) :
    Check (.outside why) s post ↔ stuckOwner why ≠ some .typing ∧ Listed s := by
  unfold Walk.outside
  split
  · rename_i h; rw [h]; change (TypeWalkEnd.fault = .stops ∧ Listed s) ↔ _; simp
  · rename_i h; exact ⟨fun g => ⟨h,g.2⟩, fun g => ⟨rfl,g.2⟩⟩

theorem untyped (s : WalkState T) (post : A → WalkState T → Prop) :
    ¬ Check .untyped s post := fun h => TypeWalkEnd.noConfusion h.1

theorem bounded {post : B → WalkState T → Prop} {w : A → Walk T B}
    (endOk : Bounded post) (g : ∀ a, Grows (w a)) :
    Bounded (fun a t => Check (w a) t post) := by
  intro a t h
  apply List.IsPrefix.trans (g a t)
  unfold Check at h
  cases e : (ExceptT.run (w a)).run t with
  | mk res u =>
    rw [e] at h
    cases res with
    | ok b => exact endOk b u h
    | error => exact h.2

/-! ## What a row has run -/

/-- An evaluation hands its value to whatever continuation it is given, one
that ends in any kind of control. -/
abbrev Cps (B : Type) := ∀ P : Type, (B → Row P) → Row P

/-- These answers take the evaluation to the value `b`. -/
def Ran (ev : Cps B) (b : B) (taken : List Held) : Prop :=
  ∀ (k : B → Row Held) ys, KeySite.replay (ev Held k) (taken ++ ys) = KeySite.replay (k b) ys

/-- The answers of one read or consumption are its value, so they are also
those of a read of any other place. -/
theorem Ran.one {p : Place} {copy : Option Bool} {q : Place} {v : Held} {taken : List Held}
    (h : Ran (fun _ k => takeOne p copy k) v taken) : Ran (fun _ k => .read q k) v taken := by
  have back := h (fun v => .finish (.goto v)) []
  cases copy with
  | none => cases taken <;> cases back
  | some moved =>
    cases taken with
    | nil => cases moved <;> cases back
    | cons a taken =>
      intro k ys
      cases moved <;> exact h k ys

/-- The answers so far take what the row ran before this point to the value
it hands on. -/
def Passed (act : ActId) (before : Sofar A) (a : A) (used : List Held) : Prop :=
  ∀ (k : A → Row Held) ys, KeySite.replay (before act k) (used ++ ys) = KeySite.replay (k a) ys

/-- What holds of the answers once an evaluation has handed on `b`. -/
def After (Q : List Held → Prop) (ev : Cps B) (b : B) (used : List Held) : Prop :=
  ∃ first taken, Q first ∧ Ran ev b taken ∧ used = first ++ taken

/-- No answer has been used. -/
abbrev Fresh (used : List Held) : Prop := used = []

variable {Q : List Held → Prop}

theorem After.pure {b : B} {used : List Held} (h : Q used) : After Q (fun _ k => k b) b used :=
  ⟨used, [], h, fun _ _ => rfl, (List.append_nil _).symm⟩

theorem After.join {C : Type} {ev : Cps B} {f : B → Cps C} {b : B} {c : C} {used : List Held}
    (h : After (After Q ev b) (f b) c used) : After Q (fun P k => ev P fun b => f b P k) c used := by
  obtain ⟨_, more, ⟨first, taken, q, ran, rfl⟩, then_, rfl⟩ := h
  refine ⟨first, taken ++ more, q, fun k ys => ?_, List.append_assoc ..⟩
  rw [List.append_assoc]
  exact (ran (fun b => f b Held k) _).trans (then_ k ys)

/-- The walk's account of what the row ran before agrees with its answers. -/
abbrev Knows (act : ActId) (before : Sofar A) (a : A) (Q : List Held → Prop) : Prop :=
  ∀ used, Q used → Passed act before a used

section
variable {act : ActId} {C D E : Type} {before : Sofar A} {a : A} {next_ : A → Sofar C} {c : C}

theorem Knows.start : Knows act .start () Fresh := by
  rintro _ rfl _ _
  rfl

theorem Knows.drop (h : Knows act before a Q) : Knows act before.drop () Q :=
  fun used q k ys => h used q (fun _ => k ()) ys

/-- The point moves on without a read. -/
theorem Knows.pass (h : Knows act before a Q) (same : ∀ k, next_ a act k = k c) :
    Knows act (before.and next_) c Q := fun used q k ys => by
  refine (h used q (fun a => next_ a act k) ys).trans ?_
  change KeySite.replay (next_ a act k) ys = _
  rw [same]

theorem Knows.and {ev : Cps B} {b : B} (h : Knows act before a Q)
    (step : ∀ taken, Ran ev b taken → ∀ (k : C → Row Held) ys,
      KeySite.replay (next_ a act k) (taken ++ ys) = KeySite.replay (k c) ys) :
    Knows act (before.and next_) c (After Q ev b) := by
  rintro _ ⟨first, taken, q, ran, rfl⟩ k ys
  rw [List.append_assoc]
  exact (h first q (fun a => next_ a act k) _).trans (step taken ran k ys)

theorem Knows.and₂ {ev : Cps B} {ev' : Cps D} {b : B} {d : D} (h : Knows act before a Q)
    (step : ∀ s t, Ran ev b s → Ran ev' d t → ∀ (k : C → Row Held) ys,
      KeySite.replay (next_ a act k) (s ++ (t ++ ys)) = KeySite.replay (k c) ys) :
    Knows act (before.and next_) c (After (After Q ev b) ev' d) := by
  rintro _ ⟨_, t, ⟨first, s, q, one, rfl⟩, two, rfl⟩ k ys
  rw [List.append_assoc, List.append_assoc]
  exact (h first q (fun a => next_ a act k) _).trans (step s t one two k ys)

theorem Knows.and₃ {ev : Cps B} {ev' : Cps D} {ev'' : Cps E} {b : B} {d : D} {e : E} (h : Knows act before a Q)
    (step : ∀ s t u, Ran ev b s → Ran ev' d t → Ran ev'' e u → ∀ (k : C → Row Held) ys,
      KeySite.replay (next_ a act k) (s ++ (t ++ (u ++ ys))) = KeySite.replay (k c) ys) :
    Knows act (before.and next_) c (After (After (After Q ev b) ev' d) ev'' e) := by
  rintro _ ⟨_, u, ⟨_, t, ⟨first, s, q, one, rfl⟩, two, rfl⟩, three, rfl⟩ k ys
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  exact (h first q (fun a => next_ a act k) _).trans (step s t u one two three k ys)

theorem Knows.taken {p : Place} {copy : Option Bool} {v : Held} :
    Knows act .taken () (After Fresh (fun _ k => takeOne p copy k) v) := by
  rintro _ ⟨_, taken, rfl, ran, rfl⟩ k ys
  exact ran.one (q := Place.binding act "") (fun _ => k ()) ys
end

/-! ## Following the reads -/

/-- The common continuation rules, over the walk's state and the answers the
row has used. The index lets all dispatch continuations be followed at once.
A key is reached with the answers that take its site's evaluation to its
range, and leaves one marker of the walk for all the bytes it reads. -/
structure Rules (tc : TypeCells T) (act : ActId) (R : WalkState T → List Held → (I → Row P) → Prop) : Prop where
  read : ∀ a t o ss used p (k : Held → I → Row P), a ≠ some .keyByte →
    (∀ v, Kind.admitsAt tc a v → R ⟨t,o+1,ss⟩ (used ++ [v]) (k v)) → R ⟨a :: t,o,ss⟩ used (fun i => .read p fun v => k v i)
  consume : ∀ a t o ss used p mark (k : Held → I → Row P), a ≠ some .keyByte →
    (∀ v, Kind.admitsAt tc a v → R ⟨t,o+1,ss⟩ (used ++ [v]) (k v)) →
    R ⟨a :: t,o,ss⟩ used (fun i => .consume p (fun v => k v i) mark)
  write : ∀ t used p v n, R t used n → R t used (fun i => .write p v (n i))
  outside : ∀ t used why, stuckOwner why ≠ some .typing → R t used (fun _ => .outside why)
  key : ∀ (site : KeySite) t ss used base ps ds (k : Prelude.MapKey → I → Row P),
    KeySite.replay (site.evaluate act) used = some (.range base ps ds) →
    Listed ⟨t,site.stop+1,ss ++ [site]⟩ →
    (∀ key taken, taken.length = ps.length → Ran (fun _ k => Row.readKeyBytes ps k) key taken →
      R ⟨t,site.stop+1,ss ++ [site]⟩ (used ++ taken) (k key)) →
    R ⟨some .keyByte :: t,site.stop,ss⟩ used (fun i => Row.readKeyBytes ps fun key => k key i)

variable {act : ActId} {R : WalkState T → List Held → (I → Row P) → Prop}

/-- The rows are followed from every sequence of answers that `Q` admits. -/
def At (R : WalkState T → List Held → (I → Row P) → Prop) (Q : List Held → Prop) (s : WalkState T)
    (ev : I → Row P) : Prop := ∀ used, Q used → R s used ev

omit [Journal T] in
theorem At.mono {Q' : List Held → Prop} {s : WalkState T} {ev : I → Row P} (h : At R Q s ev)
    (le : ∀ used, Q' used → Q used) : At R Q' s ev := fun used q => h used (le used q)

def advance (s : WalkState T) (t : Tape T) := { s with rest := t, offset := s.offset + 1 }

theorem next {s : WalkState T} {post : Kind T → WalkState T → Prop}
    (h : Check Walk.next s post) :
    ∃ a t, s.rest = some a :: t ∧ a ≠ .keyByte ∧ post a (advance s t) := by
  obtain ⟨rest, off, sites⟩ := s
  match rest with
  | [] | none :: _ => cases show TypeWalkEnd.fault = .stops from h.1
  | some a :: t =>
    cases a <;> first | exact ⟨_, _, rfl, by simp, h⟩ | cases show TypeWalkEnd.fault = .stops from h.1


variable [DecidableEq T] {x : SourceTypes T} {prm : RowParams} {src : Source}

omit [DecidableEq T] [Journal T] in
theorem word (sound : x.Sound tc prm src) {v : Held} (h : (Kind.value tc.word).admits tc v) :
    ∃ z, v = .owned (.int 64 false z) ∧ inRange 64 false z = true := by
  obtain ⟨v, rfl, fit⟩ := Kind.admits_value h
  obtain ⟨z, rfl, ok⟩ := Owned.isInt_iff.mp ((sound.word v).mp fit)
  exact ⟨z, rfl, ok⟩


/-- A walk and an evaluation go together: wherever the walk returns, the
evaluation hands on a value the result relation admits, and the answers used
since are the ones it needs. -/
def Gives (R : WalkState T → List Held → (I → Row P) → Prop) (Q : List Held → Prop) (rel : A → B → Prop)
    (w : Walk T A) (ev : Cps B) : Prop :=
  ∀ ⦃s post⦄, Bounded post → Check w s post → ∀ (k : B → I → Row P),
    (∀ a t, post a t → ∀ b, rel a b → At R (After Q ev b) t (k b)) →
      At R Q s (fun i => ev P fun b => k b i)

section
omit [DecidableEq T]

theorem Gives.bind {C D : Type} {rel : A → B → Prop} {out : C → D → Prop}
    {w : Walk T A} {ev : Cps B} (g : Gives R Q rel w ev)
    {f : A → Walk T C} {j : B → Cps D}
    (step : ∀ a b, rel a b → Gives R (After Q ev b) out (f a) (j b))
    (grows : ∀ a, Grows (f a) := by intro; growSuffix) :
    Gives R Q out (w >>= f) (fun P k => ev P fun b => j b P k) := by
  intro s post endOk h k next
  rw [RowProgress.bind] at h
  exact g (bounded endOk grows) h (fun b i => j b P (fun d => k d i)) fun a _ ok b good =>
    step a b good endOk ok k fun c t yes d fine => (next c t yes d fine).mono fun _ => After.join

/-- The row stops here for a reason that is no typing fault. -/
theorem Gives.halt (r : Rules tc act R) {rel : A → B → Prop} {w : Walk T A} {why : String}
    (owner : stuckOwner why ≠ some .typing) : Gives R Q rel w (fun _ _ => .outside why) :=
  fun _ _ _ _ _ _ _ _ => r.outside _ _ _ owner

theorem Gives.stop (r : Rules tc act R) (rel : A → B → Prop) (why : String) :
    Gives R Q rel (.outside why) (fun _ _ => .outside why) :=
  fun _ _ _ h _ _ _ _ => r.outside _ _ _ ((outside ..).mp h).1

/-- The walk rules the row's case out. -/
theorem Gives.fault {rel : A → B → Prop} {ev : Cps B} : Gives R Q rel .untyped ev :=
  fun _ _ _ h => (untyped _ _ h).elim

theorem Gives.wrong {rel : A → B → Prop} {why : String} {ev : Cps B} (owner : stuckOwner why = some .typing) :
    Gives R Q rel (.outside why) ev :=
  fun _ _ _ h => absurd owner ((outside ..).mp h).1

theorem Gives.wrongFirst {C : Type} {rel : C → B → Prop} {why : String} {f : A → Walk T C} {ev : Cps B}
    (owner : stuckOwner why = some .typing) : Gives R Q rel (.outside why >>= f) ev :=
  fun _ _ _ h => absurd owner ((outside ..).mp ((RowProgress.bind ..).mp h)).1

theorem Gives.pure {rel : A → B → Prop} {a : A} {b : B} (good : rel a b) :
    Gives R Q rel (Pure.pure a) (fun _ k => k b) :=
  fun _ _ _ h _ k => (k _ _ h _ good).mono fun _ => After.pure

/-- The rest of an evaluation that the walk has no step for. -/
theorem Gives.rest {D : Type} {rel : A → B → Prop} {out : A → D → Prop} {w : Walk T A} {ev : Cps B}
    (g : Gives R Q rel w ev) {j : B → Cps D}
    (step : ∀ a b, rel a b → Gives R (After Q ev b) out (Pure.pure a) (j b)) :
    Gives R Q out w (fun P k => ev P fun b => j b P k) := by
  have h := g.bind step (fun _ => Grows.pure _)
  rwa [bind_pure] at h

theorem Gives.write (r : Rules tc act R) {rel : A → B → Prop} {w : Walk T A} {ev : Cps B} (p : Place) (v : Held)
    (g : Gives R Q rel w ev) : Gives R Q rel w (fun P k => .write p v (ev P k)) := by
  intro s post bound h k cont used q
  refine r.write _ _ _ _ _ (g bound h k (fun a t ok b good => (cont a t ok b good).mono ?_) used q)
  rintro _ ⟨first, taken, q, ran, rfl⟩
  exact ⟨first, taken, q, fun k ys => by simpa only [KeySite.replay] using ran k ys, rfl⟩

theorem Gives.read (r : Rules tc act R) (p : Place) :
    Gives R Q (fun a v => a.admits tc v) Walk.next (fun _ k => .read p k) := by
  intro s post _ h k cont used q
  obtain ⟨a,t,eq,ne,ok⟩ := next h
  obtain ⟨rest,o,ss⟩ := s
  change rest = _ at eq
  subst rest
  exact r.read _ _ _ _ _ _ k (by simpa using ne) fun v fit =>
    cont a _ ok v fit _ ⟨used,[v],q,fun _ _ => rfl,rfl⟩

theorem Gives.consume (r : Rules tc act R) (p : Place) (mark := false) :
    Gives R Q (fun a v => a.admits tc v) Walk.next (fun _ k => .consume p k mark) := by
  intro s post _ h k cont used q
  obtain ⟨a,t,eq,ne,ok⟩ := next h
  obtain ⟨rest,o,ss⟩ := s
  change rest = _ at eq
  subst rest
  exact r.consume _ _ _ _ _ _ _ k (by simpa using ne) fun v fit =>
    cont a _ ok v fit _ ⟨used,[v],q,fun _ _ => rfl,rfl⟩

theorem skip {s : WalkState T} {post : Unit → WalkState T → Prop} (h : Check Walk.skip s post) :
    ∃ a t, s.rest = a :: t ∧ a ≠ some .keyByte ∧ post () (advance s t) := by
  obtain ⟨rest,off,sites⟩ := s
  match rest with
  | [] | some .keyByte :: _ => cases show TypeWalkEnd.fault = .stops from h.1
  | none :: _ | some (.value _) :: _ | some .ref :: _ | some (.run _) :: _ =>
    exact ⟨_,_,rfl,by simp,h⟩

theorem Gives.skip (r : Rules tc act R) (p : Place) :
    Gives R Q (fun _ _ => True) Walk.skip (fun _ k => .read p k) := by
  intro s post _ h k cont used q
  obtain ⟨a,t,eq,ne,ok⟩ := RowProgress.skip h
  obtain ⟨rest,o,ss⟩ := s
  change rest = _ at eq
  subst rest
  exact r.read _ _ _ _ _ _ k ne fun v _ => cont _ _ ok v trivial _ ⟨used,[v],q,fun _ _ => rfl,rfl⟩

theorem Gives.move (r : Rules tc act R) (p : Place) (mark : Bool) :
    Gives R Q (fun _ _ => True) Walk.skip (fun _ k => .consume p k mark) := by
  intro s post _ h k cont used q
  obtain ⟨a,t,eq,ne,ok⟩ := RowProgress.skip h
  obtain ⟨rest,o,ss⟩ := s
  change rest = _ at eq
  subst rest
  exact r.consume _ _ _ _ _ _ _ k ne fun v _ => cont _ _ ok v trivial _ ⟨used,[v],q,fun _ _ => rfl,rfl⟩

/-- The bytes of the key a subscript has reached. The answers so far take the
site's evaluation to the range they are of. -/
theorem Gives.key (r : Rules tc act R) {operand : Tree} {evaluate : ActId → Row Held} {base : RunBase}
    {ps ds : List Place} (known : ∀ used, Q used → KeySite.replay (evaluate act) used = some (.range base ps ds)) :
    Gives R Q (fun _ _ => True) (Walk.keyBlock operand evaluate) (fun _ k => Row.readKeyBytes ps k) := by
  rintro ⟨rest,o,ss⟩ post bound h k cont used q
  match rest with
  | some .keyByte :: t =>
    have good : post () ⟨t,o+1,ss ++ [⟨operand,o,evaluate⟩]⟩ := h
    exact r.key ⟨operand,o,evaluate⟩ _ _ _ _ _ _ k (known used q) (bound () _ good) fun key taken _ ran =>
      cont () _ good key trivial _ ⟨used,taken,q,ran,rfl⟩
  | [] | none :: _ | some (.value _) :: _ | some .ref :: _ | some (.run _) :: _ =>
    cases show TypeWalkEnd.fault = .stops from h.1

theorem Gives.literal {v : Owned} :
    Gives R Q (fun a h => a.admits tc h) (Walk.literal x tc v) (fun _ k => k (.owned v)) := by
  unfold Walk.literal
  split
  · split
    · rename_i fit; exact Gives.pure fit
    · exact Gives.fault
  · exact Gives.fault

theorem Gives.count (r : Rules tc act R) {a : Kind T} {v : Held} (good : a.admits tc v) :
    Gives R Q (fun b h => b.admits tc h) (Walk.count tc a) (fun _ k => withCount k v) := by
  cases a <;> cases v <;> simp only [Walk.count, withCount, derefStep] <;>
    first | exact Gives.stop r _ _ | exact Gives.pure good.2 | cases good
end

theorem Gives.word (r : Rules tc act R) (sound : x.Sound tc prm src) {why : String}
    (owner : stuckOwner why = some .typing) (p : Place) :
    Gives R Q (fun _ v => ∃ z, v = .owned (.int 64 false z)) (Walk.word tc why) (fun _ k => .read p k) := by
  intro s post bound h k cont
  rw [Walk.word, RowProgress.bind] at h
  refine Gives.read r p (bounded bound (by intro; growWalk)) h k ?_
  intro a t ok v fit
  split at ok
  · rename_i eq
    subst a
    obtain ⟨z,rfl,_⟩ := RowProgress.word sound fit
    exact cont _ t ok _ ⟨z,rfl⟩
  · exact absurd owner ((outside ..).mp ok).1

/-- The head and the capacity a slot is selected by. -/
theorem Gives.heads (r : Rules tc act R) (sound : x.Sound tc prm src) (sub : Subscript) (p q : Place) {D : Type}
    {out : Unit → D → Prop} {j : Nat → Nat → Cps D}
    (step : ∀ Q' : List Held → Prop, ∀ a b, Gives R Q' out (Pure.pure ()) (j a b)) :
    Gives R Q out (Walk.slot tc sub) (fun P k => if sub.reads then
      .read p fun
        | .owned (.int 64 false a) => .read q fun
          | .owned (.int 64 false b) => j a.toNat b.toNat P k
          | _ => .outside "a capacity that is no u64"
        | _ => .outside "a head that is no u64"
      else j 0 0 P k) := by
  unfold Walk.slot
  split
  · refine (Gives.word r sound (by decide +kernel) p).bind (j := fun v P k => match v with
      | .owned (.int 64 false a) => .read q fun
        | .owned (.int 64 false b) => j a.toNat b.toNat P k
        | _ => .outside "a capacity that is no u64"
      | _ => .outside "a head that is no u64") ?_ (by intro; unfold Walk.word; growWalk)
    rintro _ _ ⟨a,rfl⟩
    refine (Gives.word r sound (by decide +kernel) q).rest (j := fun v P k => match v with
      | .owned (.int 64 false b) => j a.toNat b.toNat P k
      | _ => .outside "a capacity that is no u64") ?_
    rintro _ _ ⟨b,rfl⟩
    exact step _ a.toNat b.toNat
  · exact step _ 0 0

theorem Gives.slot (r : Rules tc act R) (sound : x.Sound tc prm src) (sub : Subscript) (p : Place) (i : Nat) :
    Gives R Q (fun _ _ => True) (Walk.slot tc sub) (fun _ k => withSlot sub p i k) :=
  Gives.heads r sound sub _ _ (j := fun h c _ k => k { p with path := p.path ++ Layout.slotPath (sub.slot h c i) })
    fun _ _ _ => Gives.pure trivial

theorem Gives.between (r : Rules tc act R) (sound : x.Sound tc prm src)
    {a l u : Kind T} {base lo hi : Held} (sub : Option Subscript)
    (ha : a.admits tc base) (hl : l.admits tc lo) (hu : u.admits tc hi) :
    Gives R Q (fun b h => b.admits tc h) (Walk.between tc sub a l u)
      (fun _ k => withRun sub base lo hi k) := by
  unfold Walk.between
  split
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨i,rfl,_⟩ := RowProgress.word sound hl
    obtain ⟨j,rfl,hj⟩ := RowProgress.word sound hu
    have fits : ∀ n : Nat, n ≤ j.toNat → fitsTy tc tc.word (.int 64 false n) = true := by
      intro n le
      apply (sound.word _).mpr
      simp [Owned.isInt, inRange]
      simp [inRange] at hj
      omega
    simp only [withRun]
    by_cases lt : j.toNat < i.toNat
    · simp only [lt, ↓reduceIte]
      exact Gives.halt r (by decide +kernel)
    simp only [lt, ↓reduceIte]
    cases a <;> cases base <;> try cases ha
    · exact Gives.wrong (by decide +kernel)
    · rename_i q deps
      cases sub with
      | none => exact Gives.halt r (by decide +kernel)
      | some sub =>
        refine Gives.bind (f := fun _ => Pure.pure (Kind.run false)) (rel := fun _ (c : Nat × Nat) => True) (ev := fun P k => if sub.reads then
            .read { q with path := q.path ++ [Layout.head] } fun
              | .owned (.int 64 false a) => .read { q with path := q.path ++ [Layout.cap] } fun
                | .owned (.int 64 false b) => k (a.toNat, b.toNat)
                | _ => .outside "a capacity that is no u64"
              | _ => .outside "a head that is no u64"
            else k (0, 0))
          (j := fun c _ k => k (Held.range (q.run.advance i.toNat) (slotPlaces sub q c.1 c.2 (offsets i.toNat j.toNat)) deps))
          (Gives.heads r sound sub _ _ (j := fun a b _ k => k (a, b)) fun _ _ _ => Gives.pure trivial) ?_
        intro _ c _
        refine Gives.pure (a := Kind.run false) ⟨rfl, fits _ ?_⟩
        simp [slotPlaces, offsets]
    · rename_i b es deps hb len
      by_cases past : es.length < j.toNat
      · simp only [past, ↓reduceIte]
        exact Gives.halt r (by decide +kernel)
      simp only [past, ↓reduceIte]
      refine Gives.pure ⟨(RunBase.advance_keyed _ _).trans hb, fits _ ?_⟩
      simp only [List.length_take]
      omega
    · exact Gives.fault
  · exact Gives.wrong (by decide +kernel)

end Kernel.RowProgress
