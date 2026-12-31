module

public import Whitefoot.RowTypeTables
public import Whitefoot.TypingProof
public import Whitefoot.WalkPrefix
public import Whitefoot.ConcurrencyProof.OperandRows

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

/-- A key operand is a row in its own right. Its last state records the
offset immediately before the block. Nested operands finish first. -/
inductive Capture (tc : TypeCells T) :
    (WalkState T → Held → Prop) → WalkState T → Row Held → Prop where
  | done {post : WalkState T → Held → Prop} {s v} : post s v → Capture tc post s (Operand.back v)
  | read {post a t o ss p k} : a ≠ some .keyByte →
      (∀ v, Kind.admitsAt tc a v → Capture tc post ⟨t,o+1,ss⟩ (k v)) →
      Capture tc post ⟨a :: t,o,ss⟩ (.read p k)
  | consume {post a t o ss p k mark} : a ≠ some .keyByte →
      (∀ v, Kind.admitsAt tc a v → Capture tc post ⟨t,o+1,ss⟩ (k v)) →
      Capture tc post ⟨a :: t,o,ss⟩ (.consume p k mark)
  | write {post s p v n} : Capture tc post s n → Capture tc post s (.write p v n)
  | outside {post s why} : stuckOwner why ≠ some .typing → Capture tc post s (.outside why)
  | key {post} {s : WalkState T} {prm : RowParams} {src act scope fuel operand}
      {K : WalkState T → List Place → Prop} {k : Prelude.MapKey → List Place → Row Held}
      (inner : Capture tc (fun t v => ∃ b ps ds, v = .range b ps ds ∧ K t ps) s
        (withAtom prm src act scope fuel operand Operand.back))
      (shape : ∀ t ps, K t ps → ∃ tail, t.rest = some .keyByte :: tail ∧
        let u : WalkState T := ⟨tail,t.offset+1,t.sites ++
          [⟨operand,s.offset,t.offset,fun a => withAtom prm src a scope fuel operand Operand.back⟩]⟩
        Listed u)
      (next : ∀ t ps, K t ps → ∀ tail, t.rest = some .keyByte :: tail →
        ∀ key : Prelude.MapKey, key.length = ps.length → Capture tc post
          ⟨tail,t.offset+1,t.sites ++ [⟨operand,s.offset,t.offset,fun a => withAtom prm src a scope fuel operand Operand.back⟩]⟩
          (k key ps)) :
      Capture tc post s (withAtom prm src act scope fuel operand fun v =>
        match v with
        | .range _ ps _ => Row.readKeyBytes ps fun key => k key ps
        | _ => .outside "a map subscript needs a map and a byte range")

/-- Common continuation rules. The index lets all dispatch continuations
be followed at once. A key is still one block at this stage. -/
structure Rules (tc : TypeCells T) (R : WalkState T → (I → Row P) → Prop) : Prop where
  read : ∀ a t o ss p (k : Held → I → Row P), a ≠ some .keyByte →
    (∀ v, Kind.admitsAt tc a v → R ⟨t,o+1,ss⟩ (k v)) → R ⟨a :: t,o,ss⟩ (fun i => .read p fun v => k v i)
  consume : ∀ a t o ss p mark (k : Held → I → Row P), a ≠ some .keyByte →
    (∀ v, Kind.admitsAt tc a v → R ⟨t,o+1,ss⟩ (k v)) → R ⟨a :: t,o,ss⟩ (fun i => .consume p (fun v => k v i) mark)
  write : ∀ t p v n, R t n → R t (fun i => .write p v (n i))
  outside : ∀ t why, stuckOwner why ≠ some .typing → R t (fun _ => .outside why)
  key : ∀ (s : WalkState T) (prm : RowParams) (src : Source) (act : ActId) scope fuel operand
      (K : WalkState T → List Place → Prop) (k : Prelude.MapKey → List Place → I → Row P),
    Capture tc (fun t v => ∃ b ps ds, v = .range b ps ds ∧ K t ps) s
      (withAtom prm src act scope fuel operand Operand.back) →
    (∀ t ps, K t ps → ∃ tail, t.rest = some .keyByte :: tail ∧
      let u : WalkState T := ⟨tail,t.offset+1,t.sites ++
        [⟨operand,s.offset,t.offset,fun a => withAtom prm src a scope fuel operand Operand.back⟩]⟩
      Listed u ∧ ∀ key : Prelude.MapKey, key.length = ps.length → R u (k key ps)) →
    R s (fun i => withAtom prm src act scope fuel operand fun v =>
      match v with
      | .range _ ps _ => Row.readKeyBytes ps fun key => k key ps i
      | _ => .outside "a map subscript needs a map and a byte range")

theorem captureRules (tc : TypeCells T) (post : WalkState T → Held → Prop) :
    Rules tc (fun s (ev : Unit → Row Held) => Capture tc post s (ev ())) where
  read _ _ _ _ _ _ ne k := .read ne k
  consume _ _ _ _ _ _ _ ne k := .consume ne k
  write _ _ _ _ h := .write h
  outside _ _ h := .outside h
  key _ _ _ _ _ _ _ _ k h cont := by
    apply Capture.key (k := fun bs ps => k bs ps ()) h
    · intro t ps ok
      obtain ⟨tail,e,l,_⟩ := cont t ps ok
      exact ⟨tail,e,l⟩
    · intro t ps ok tail e
      obtain ⟨u,d,_,next⟩ := cont t ps ok
      rw [e] at d
      cases d
      exact next

variable {R : WalkState T → (I → Row P) → Prop}

def advance (s : WalkState T) (t : Tape T) := { s with rest := t, offset := s.offset + 1 }

theorem next {s : WalkState T} {post : Kind T → WalkState T → Prop}
    (h : Check Walk.next s post) :
    ∃ a t, s.rest = some a :: t ∧ a ≠ .keyByte ∧ post a (advance s t) := by
  obtain ⟨rest, off, sites⟩ := s
  match rest with
  | [] | none :: _ => cases show TypeWalkEnd.fault = .stops from h.1
  | some a :: t =>
    cases a <;> first | exact ⟨_, _, rfl, by simp, h⟩ | cases show TypeWalkEnd.fault = .stops from h.1

theorem read (r : Rules tc R) {s : WalkState T} {post : Kind T → WalkState T → Prop}
    (h : Check Walk.next s post) (p : Place) (k : Held → I → Row P)
    (cont : ∀ a t, post a t → ∀ v, a.admits tc v → R t (k v)) :
    R s (fun i => .read p fun v => k v i) := by
  obtain ⟨a,t,eq,ne,ok⟩ := next h
  obtain ⟨rest,o,ss⟩ := s
  change rest = _ at eq
  subst rest
  exact r.read _ _ _ _ _ k (by simpa using ne) (cont a _ ok)

theorem consume (r : Rules tc R) {s : WalkState T} {post : Kind T → WalkState T → Prop}
    (h : Check Walk.next s post) (p : Place) (mark : Bool) (k : Held → I → Row P)
    (cont : ∀ a t, post a t → ∀ v, a.admits tc v → R t (k v)) :
    R s (fun i => .consume p (fun v => k v i) mark) := by
  obtain ⟨a,t,eq,ne,ok⟩ := next h
  obtain ⟨rest,o,ss⟩ := s
  change rest = _ at eq
  subst rest
  exact r.consume _ _ _ _ _ _ k (by simpa using ne) (cont a _ ok)

variable [DecidableEq T] {x : SourceTypes T} {prm : RowParams} {src : Source}

omit [DecidableEq T] [Journal T] in
theorem word (sound : x.Sound tc prm src) {v : Held} (h : (Kind.value tc.word).admits tc v) :
    ∃ z, v = .owned (.int 64 false z) ∧ inRange 64 false z = true := by
  obtain ⟨v, rfl, fit⟩ := Kind.admits_value h
  obtain ⟨z, rfl, ok⟩ := Owned.isInt_iff.mp ((sound.word v).mp fit)
  exact ⟨z, rfl, ok⟩

theorem readWord (r : Rules tc R) (sound : x.Sound tc prm src)
    {s : WalkState T} {post : Unit → WalkState T → Prop} {why : String}
    (h : Check (Walk.word tc why) s post) (owner : stuckOwner why = some .typing)
    (p : Place) (k : Held → I → Row P)
    (cont : ∀ t, post () t → ∀ z, R t (k (.owned (.int 64 false z)))) :
    R s (fun i => .read p fun v => k v i) := by
  rw [Walk.word, bind] at h
  apply read r h
  intro a t ok v fit
  split at ok
  · rename_i eq
    subst a
    obtain ⟨z, rfl, _⟩ := word sound fit
    exact cont t ok z
  · exact absurd owner ((outside ..).mp ok).1


/-- The result relation applies wherever the walk returns. -/
def Gives (R : WalkState T → (I → Row P) → Prop) (rel : A → B → Prop) (w : Walk T A)
    (ev : (B → Row P) → Row P) : Prop :=
  ∀ ⦃s post⦄, Bounded post → Check w s post → ∀ (k : B → I → Row P),
    (∀ a t, post a t → ∀ b, rel a b → R t (k b)) →
      R s (fun i => ev fun b => k b i)

omit [DecidableEq T] in
theorem Gives.bind {C D : Type} {rel : A → B → Prop} {out : C → D → Prop}
    {w : Walk T A} {ev : (B → Row P) → Row P} (g : Gives R rel w ev)
    {f : A → Walk T C} {j : B → (D → Row P) → Row P}
    (step : ∀ a b, rel a b → Gives R out (f a) (j b))
    (grows : ∀ a, Grows (f a) := by intro; growSuffix) :
    Gives R out (w >>= f) (fun k => ev fun b => j b k) := by
  intro s post endOk h k next
  rw [RowProgress.bind] at h
  exact g (bounded endOk grows) h (fun b i => j b (fun d => k d i)) fun a _ ok b good => step a b good endOk ok k next

omit [DecidableEq T] in
theorem Gives.stop (r : Rules tc R) (rel : A → B → Prop) (why : String) :
    Gives R rel (.outside why) (fun _ => .outside why) :=
  fun _ _ _ h _ _ => r.outside _ _ ((outside ..).mp h).1

omit [DecidableEq T] in
theorem Gives.pure {rel : A → B → Prop} {a : A} {b : B} (good : rel a b) :
    Gives R rel (Pure.pure a) (fun k => k b) := fun _ _ _ h _ k => k _ _ h _ good

omit [DecidableEq T] in
theorem Gives.read (r : Rules tc R) (p : Place) :
    Gives R (fun a v => a.admits tc v) Walk.next (Row.read p) :=
  fun _ _ _ h k next => RowProgress.read r h p k next

omit [DecidableEq T] in
theorem Gives.consume (r : Rules tc R) (p : Place) (mark := false) :
    Gives R (fun a v => a.admits tc v) Walk.next (fun k => .consume p k mark) :=
  fun _ _ _ h k next => RowProgress.consume r h p mark k next

omit [DecidableEq T] in
theorem Gives.literal {v : Owned} :
    Gives R (fun a h => a.admits tc h) (Walk.literal x tc v) (fun k => k (.owned v)) := by
  unfold Walk.literal
  split
  · split
    · rename_i fit; exact fun _ _ _ h _ cont => cont _ _ h _ fit
    · exact fun _ _ _ h => (untyped _ _ h).elim
  · exact fun _ _ _ h => (untyped _ _ h).elim

omit [DecidableEq T] in
theorem Gives.count (r : Rules tc R) {a : Kind T} {v : Held} (good : a.admits tc v) :
    Gives R (fun b h => b.admits tc h) (Walk.count tc a) (fun k => withCount k v) := by
  cases a <;> cases v <;> simp only [Walk.count, withCount, derefStep] <;>
    first | exact Gives.stop r _ _ | exact fun _ _ _ h _ k => k _ _ h _ good.2 | cases good

theorem slot (r : Rules tc R) (sound : x.Sound tc prm src)
    {s : WalkState T} {post : Unit → WalkState T → Prop} {sub : Subscript}
    (h : Check (Walk.slot tc sub) s post)
    (k : Nat → Nat → I → Row P) (p q : Place)
    (cont : ∀ t, post () t → ∀ a b, R t (k a b)) :
    R s (fun i => if sub.reads then
      .read p fun
        | .owned (.int 64 false a) => .read q fun
          | .owned (.int 64 false b) => k a.toNat b.toNat i
          | _ => .outside "a capacity that is no u64"
        | _ => .outside "a head that is no u64"
      else k 0 0 i) := by
  unfold Walk.slot at h
  split at h
  · rename_i yes
    simp only [yes, ↓reduceIte]
    rw [bind] at h
    apply readWord r sound h (by decide +kernel)
    intro t ok a
    apply readWord r sound ok (by decide +kernel)
    intro u ok b
    exact cont u ok _ _
  · rename_i no
    simp only [no]
    exact cont _ h _ _

theorem Gives.between (r : Rules tc R) (sound : x.Sound tc prm src)
    {a l u : Kind T} {base lo hi : Held} (sub : Option Subscript)
    (ha : a.admits tc base) (hl : l.admits tc lo) (hu : u.admits tc hi) :
    Gives R (fun b h => b.admits tc h) (Walk.between tc sub a l u)
      (withRun sub base lo hi) := by
  intro s post _ check k cont
  unfold Walk.between at check
  split at check
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨i,rfl,_⟩ := word sound hl
    obtain ⟨j,rfl,hj⟩ := word sound hu
    have fits : ∀ n : Nat, n ≤ j.toNat → fitsTy tc tc.word (.int 64 false n) = true := by
      intro n le
      apply (sound.word _).mpr
      simp [Owned.isInt, inRange]
      simp [inRange] at hj
      omega
    simp only [withRun]
    by_cases lt : j.toNat < i.toNat
    · simp only [lt, ↓reduceIte]
      exact r.outside _ _ (by decide +kernel)
    simp only [lt, ↓reduceIte]
    cases a <;> cases base <;> try cases ha
    · exact absurd (by decide +kernel) ((outside ..).mp check).1
    · rename_i q deps
      cases sub with
      | none => exact r.outside _ _ (by decide +kernel)
      | some sub =>
        rw [RowProgress.bind] at check
        refine slot r sound check (fun h c => k (.range (q.run.advance i.toNat) (slotPlaces sub q h c (offsets i.toNat j.toNat)) deps))
          { q with path := q.path ++ [Layout.head] } { q with path := q.path ++ [Layout.cap] } ?_
        intro t ok h c
        apply cont _ t ok
        refine And.intro rfl (fits _ ?_)
        simp [slotPlaces, offsets]
    · rename_i b es deps hb len
      by_cases past : es.length < j.toNat
      · simp only [past, ↓reduceIte]
        exact r.outside _ _ (by decide +kernel)
      simp only [past, ↓reduceIte]
      apply cont _ _ check
      refine And.intro ((RunBase.advance_keyed _ _).trans hb) (fits _ ?_)
      simp only [List.length_take]
      omega
    · exact (untyped _ _ check).elim
  · exact absurd (by decide +kernel) ((outside ..).mp check).1

end Kernel.RowProgress
