module

public import Whitefoot.OwnProofs.HandleCount
public import Whitefoot.OwnProofs.StrandLocal
public import Whitefoot.OwnProofs.WalkOrder
public import Whitefoot.StateProof.Basics

/-!
# Where the parts of a step move handles

A step changes a machine by a few kinds of parts: a write, the arguments of a
new activation, a dropped activation, a new object, a further handle and the
ends of handles. `Moves` says of each part, and of their composition
(`Moves.trans`), how the outstanding handles, the handles the store holds and
those the strand carries change together, which states and bindings stay as
they were and which are still there, whose life goes on, and which object is
owed its end of life. An object's state or value is at the root of its kind;
`Home` says that the store has it. With them a part keeps a statement about what the store's
roots hold (`Says`), where the values it writes do.
-/

@[expose] public section


namespace Kernel
namespace HandleMoves

open HandleCount

/-- A statement about what a store's roots hold which a store with fewer roots
keeps, and one that a place's value has left. -/
structure Says where
  holds : Store → Prop
  less : ∀ {s t : Store}, (∀ r v, t.root? r = some v → s.root? r = some v) → holds s → holds t
  take : ∀ {s t : Store} {q : Place}, s.put q none = some t → holds s → holds t

/-- The statement that says nothing. -/
def Says.nothing : Says := ⟨fun _ => True, fun _ _ => trivial, fun _ _ => trivial⟩

variable {P : Type} {m m' m₂ : Machine P} {home : StrandId → StrandId} {s : StrandId} {hs : List ObjId} {o : ObjId}
  {Θ : Says}

theorem root_inj {k k' : ObjKind} {o o' : ObjId} (h : k.root o = k'.root o') : k = k' ∧ o = o' := by
  cases k <;> cases k' <;> simp_all [ObjKind.root]

theorem root_binding {k : ObjKind} {o : ObjId} {a : ActId} {x : String} : k.root o ≠ .binding a x := by
  cases k <;> simp [ObjKind.root]

/-- The store has the state or value of object `o`. -/
def Home (t : Store) (o : ObjId) : Prop := ∃ k : ObjKind, (t.root? (k.root o)).isSome = true

theorem Home.of {t : Store} {k : ObjKind} {v : Held} (h : t.root? (k.root o) = some v) : Home t o :=
  ⟨k, by rw [h]; rfl⟩

/-- Stores that agree at the roots of an object both have it or both do not. -/
theorem Home.same {t u : Store} (h : ∀ k : ObjKind, u.root? (k.root o) = t.root? (k.root o)) (home : Home t o) :
    Home u o := home.imp fun k there => by rw [h]; exact there

/-- What a store and an object table keep of each other: a state or value is
at the root the kind of its object gives, a recorded walk belongs to an
object, and no root but a binding's or an object's has a handle. -/
structure Registry (m : Machine P) : Prop where
  state : ∀ (k : ObjKind) o v, m.store.root? (k.root o) = some v → ∃ ob, m.obj? o = some ob ∧ ob.kind = k
  registered : ∀ o w, (o, w) ∈ m.walks → (m.obj? o).isSome = true
  plain : ∀ r v, m.store.root? r = some v →
    (∃ a x, r = .binding a x) ∨ (∃ (k : ObjKind) (o : ObjId), r = k.root o) ∨ v.handleList = []
  /-- An object's walk ends nothing in a value that holds no handle. -/
  bare : ∀ o w, (o, w) ∈ m.walks → ∀ v : Owned, v.handles = [] → w v = []

/-- The object is a shared one. -/
def Shared (m : Machine P) (o : ObjId) : Prop := ∃ ob, m.obj? o = some ob ∧ ob.kind = .shared

/-- What the store has of a shared object is its state. -/
theorem Registry.shared {k : ObjKind} {v : Held} (h : Registry m) (is : Shared m o)
    (root : m.store.root? (k.root o) = some v) : k = .shared := by
  obtain ⟨ob, here, kind⟩ := h.state k o v root
  obtain ⟨ob', here', shared⟩ := is
  obtain rfl := Option.some.inj (here.symm.trans here')
  exact kind.symm.trans shared

/-- The objects a strand holds have a handle, and are shared ones. -/
def StatesHeld (m : Machine P) (hs : List ObjId) : Prop := ∀ o ∈ hs, m.outstanding o ≠ 0 ∧ Shared m o

/-- Every handle of the object has ended. -/
def Spent (m : Machine P) (o : ObjId) : Prop := (m.obj? o).isSome = true ∧ m.outstanding o = 0

/-- A part of a step of strand `s`, which holds the objects `hs` and runs the
activations whose strand has the home `s`. The strand carries the handles `before` into it and `after` out of it, the
  states of the
objects `gone` leave the store, the activations `new` begin, and the ends of
life `ps` are owed after it. What `Θ` says of the store it keeps. -/
structure Moves (home : StrandId → StrandId) (s : StrandId) (hs gone : List ObjId) (new : List ActId)
    (ps : List Pending)
    (before after : ObjId → Nat) (m m' : Machine P) (Θ : Says := .nothing) : Prop where
  balance : ∀ o, m'.outstanding o + (storeHandles m.store).count o + before o =
    m.outstanding o + (storeHandles m'.store).count o + after o
  registry : Registry m → Registry m'
  unique : Unique m.store → Unique m'.store
  active : Active m.store → Active m'.store
  walks : ∀ o w, m.walk? o = some w → m'.walk? o = some w
  /-- An object keeps its kind. -/
  kinds : ∀ o ob, m.obj? o = some ob → ∃ ob', m'.obj? o = some ob' ∧ ob'.kind = ob.kind
  visits : ∀ (k : ObjKind) o w v, o ∉ hs → m'.walk? o = some w → m'.store.root? (k.root o) = some (.owned v) →
    Visits (w v) v ∨ (m.walk? o = some w ∧ m.store.root? (k.root o) = some (.owned v))
  others : ∀ a x v, home a.1 ≠ s → a ∉ new → m'.store.root? (.binding a x) = some v →
    m.store.root? (.binding a x) = some v
  /-- A binding of another strand keeps its value while its activation exists. -/
  kept : ∀ a x v, home a.1 ≠ s → a ∉ new → a ∈ m'.store.acts → m.store.root? (.binding a x) = some v →
    m'.store.root? (.binding a x) = some v
  acts : ∀ a ∈ m'.store.acts, a ∈ m.store.acts ∨ a ∈ new
  /-- The store still has the state or value of every other object. -/
  states : ∀ o, o ∉ hs → o ∉ gone → Home m.store o → Home m'.store o
  /-- An object whose life begins has its state or value in the store. -/
  born : ∀ o, o ∉ hs → o ∉ gone → life m' o = some true → life m o = some true ∨ Home m'.store o
  /-- No object lives again. -/
  over : ∀ o, life m o = some false → life m' o = some false
  due : ∀ o, m'.outstanding o = 0 → Home m'.store o →
    (m.outstanding o = 0 ∧ Home m.store o) ∨ ∃ r, Pending.endOfLife o r ∈ ps
  spent : ∀ o, Spent m o → Spent m' o
  ended : m'.ended = m.ended
  source : m'.endedByHost = m.endedByHost
  typed : Θ.holds m.store → Θ.holds m'.store

theorem Moves.shared {gone : List ObjId} {new : List ActId} {ps : List Pending} {a b : ObjId → Nat}
    (h : Moves home s hs gone new ps a b m m' Θ) (was : Shared m o) : Shared m' o := by
  obtain ⟨ob, here, kind⟩ := was
  obtain ⟨ob', there, same⟩ := h.kinds o ob here
  exact ⟨ob', there, same.trans kind⟩

theorem Moves.trans {gone gone' : List ObjId} {new new' : List ActId} {ps qs : List Pending} {a b c d : ObjId → Nat}
    (h : Moves home s hs gone new ps a b m m' Θ) (k : Moves home s hs gone' new' qs c d m' m₂ Θ) :
    Moves home s hs (gone ++ gone') (new ++ new') (ps ++ qs) (fun o => a o + c o) (fun o => b o + d o) m m₂ Θ where
  balance o := by
    have first := h.balance o
    have second := k.balance o
    show m₂.outstanding o + (storeHandles m.store).count o + (a o + c o) =
      m.outstanding o + (storeHandles m₂.store).count o + (b o + d o)
    omega
  registry r := k.registry (h.registry r)
  unique u := k.unique (h.unique u)
  active u := k.active (h.active u)
  walks o w found := k.walks o w (h.walks o w found)
  kinds o ob here := by
    obtain ⟨ob₁, mid, first⟩ := h.kinds o ob here
    obtain ⟨ob₂, there, second⟩ := k.kinds o ob₁ mid
    exact ⟨ob₂, there, second.trans first⟩
  visits kind o w v away walk root := by
    rcases k.visits kind o w v away walk root with done | ⟨walk, root⟩
    · exact .inl done
    · exact h.visits kind o w v away walk root
  others a x v ne fresh root := h.others a x v ne (fun mem => fresh (List.mem_append_left _ mem))
    (k.others a x v ne (fun mem => fresh (List.mem_append_right _ mem)) root)
  kept a x v ne fresh here root := by
    have first : a ∉ new := fun mem => fresh (List.mem_append_left _ mem)
    have second : a ∉ new' := fun mem => fresh (List.mem_append_right _ mem)
    exact k.kept a x v ne second here (h.kept a x v ne first ((k.acts a here).resolve_right second) root)
  states o away off root := k.states o away (fun mem => off (List.mem_append_right _ mem))
    (h.states o away (fun mem => off (List.mem_append_left _ mem)) root)
  born o away off lives := by
    have first : o ∉ gone := fun mem => off (List.mem_append_left _ mem)
    have second : o ∉ gone' := fun mem => off (List.mem_append_right _ mem)
    rcases k.born o away second lives with lives | root
    · exact (h.born o away first lives).imp id (k.states o away second)
    · exact .inr root
  over o done := k.over o (h.over o done)
  acts a ha := by
    rcases k.acts a ha with mem | mem
    · rcases h.acts a mem with mem | mem
      · exact .inl mem
      · exact .inr (List.mem_append_left _ mem)
    · exact .inr (List.mem_append_right _ mem)
  due o zero root := by
    rcases k.due o zero root with ⟨zero, root⟩ | mem
    · rcases h.due o zero root with done | mem
      · exact .inl done
      · exact .inr (mem.imp fun _ => List.mem_append_left _)
    · exact .inr (mem.imp fun _ => List.mem_append_right _)
  spent o done := k.spent o (h.spent o done)
  ended := k.ended.trans h.ended
  source := k.source.trans h.source
  typed says := k.typed (h.typed says)

/-- More states may have left the store. -/
theorem Moves.gone {gone gone' : List ObjId} {new : List ActId} {ps : List Pending} {a b : ObjId → Nat}
    (h : Moves home s hs gone new ps a b m m' Θ) (sub : ∀ o ∈ gone, o ∈ gone') :
      Moves home s hs gone' new ps a b m m' Θ :=
  { h with
    states := fun o away off => h.states o away fun mem => off (sub o mem)
    born := fun o away off => h.born o away fun mem => off (sub o mem) }

theorem Moves.weaken {gone : List ObjId} {new new' : List ActId} {ps qs : List Pending} {a b c d : ObjId → Nat}
    (h : Moves home s hs gone new ps a b m m' Θ) (acts : ∀ x ∈ new, x ∈ new') (owed : ∀ p ∈ ps, p ∈ qs)
    (sum : ∀ o, a o + d o = c o + b o) : Moves home s hs gone new' qs c d m m' Θ :=
  { h with
    balance := fun o => by
      have first := h.balance o
      have second := sum o
      omega
    others := fun a x v ne fresh root => h.others a x v ne (fun mem => fresh (acts a mem)) root
    kept := fun a x v ne fresh => h.kept a x v ne fun mem => fresh (acts a mem)
    acts := fun a ha => (h.acts a ha).imp id (acts a)
    due := fun o zero root => (h.due o zero root).imp id fun mem => mem.imp fun _ => owed _ }

/-- A part that changes the object table alone. -/
theorem Moves.objects {ps : List Pending} {a b : ObjId → Nat} (kinds : SameKinds m m')
    (lives : ∀ o, life m' o = life m o ∨ life m' o = some false)
    (count : ∀ o, m'.outstanding o + a o = m.outstanding o + b o)
    (owed : ∀ o, m'.outstanding o = 0 → m.outstanding o ≠ 0 → ∃ r, Pending.endOfLife o r ∈ ps)
    (spent : ∀ o, m.outstanding o = 0 → m'.outstanding o = 0)
    (store : m'.store = m.store) (walks : m'.walks = m.walks) (ended : m'.ended = m.ended)
    (source : m'.endedByHost = m.endedByHost) : Moves home s hs [] [] ps a b m m' Θ := by
  have here : ∀ o, (m'.obj? o).isSome = (m.obj? o).isSome := by
    intro o
    simpa using congrArg Option.isSome (kinds o)
  have found : ∀ o, m'.walk? o = m.walk? o := by simp [Machine.walk?, walks]
  have stays : ∀ o ob, m.obj? o = some ob → ∃ ob', m'.obj? o = some ob' ∧ ob'.kind = ob.kind := by
    intro o ob ho
    have k := kinds o
    rw [ho] at k
    exact Option.map_eq_some_iff.mp k
  constructor
  · intro o
    have := count o
    rw [store]
    omega
  · intro r
    refine ⟨fun k o v hv => ?_, fun o w hw => ?_, fun q v hv => r.plain q v (by rw [← store]; exact hv),
      fun o w hw => r.bare o w (by rw [← walks]; exact hw)⟩
    · obtain ⟨ob, ho, kind⟩ := r.state k o v (by rw [← store]; exact hv)
      obtain ⟨ob', ho', same⟩ := stays o ob ho
      exact ⟨ob', ho', same.trans kind⟩
    · rw [here]
      exact r.registered o w (by rw [← walks]; exact hw)
  · rw [store]; exact id
  · rw [store]; exact id
  · intro o w hw
    rw [found]
    exact hw
  · exact stays
  · intro k o w v _ hw hv
    rw [found] at hw
    rw [store] at hv
    exact .inr ⟨hw, hv⟩
  · intro a x v _ _ hv
    rwa [store] at hv
  · intro a x v _ _ _ hv
    rwa [store]
  · intro a ha
    exact .inl (by rwa [store] at ha)
  · intro o _ _ root
    rwa [store]
  · intro o _ _ alive
    rcases lives o with same | done
    · exact .inl (same ▸ alive)
    · rw [done] at alive
      cases alive
  · intro o done
    exact (lives o).elim (fun same => same.trans done) id
  · intro o zero root
    rw [store] at root
    by_cases was : m.outstanding o = 0
    · exact .inl ⟨was, root⟩
    · exact .inr (owed o zero was)
  · intro o done
    exact ⟨(here o).trans done.1, spent o done.2⟩
  · exact ended
  · exact source
  · rw [store]; exact id

/-- A part that changes none of the objects, the store and the walks. -/
theorem Moves.still (objects : m'.objects = m.objects) (store : m'.store = m.store) (walks : m'.walks = m.walks)
    (ended : m'.ended = m.ended) (source : m'.endedByHost = m.endedByHost) :
    Moves home s hs [] [] [] (fun _ => 0) (fun _ => 0) m m' Θ := by
  have same : ∀ o, m'.obj? o = m.obj? o := by simp [Machine.obj?, objects]
  have count : ∀ o, m'.outstanding o = m.outstanding o := by simp [Machine.outstanding, same]
  exact .objects (fun o => by rw [same]) (fun o => .inl (by simp [life, same])) (fun o => by rw [count]) (fun o zero ne => absurd (count o ▸ zero) ne)
    (fun o zero => (count o).trans zero) store walks ended source

theorem Moves.emit (m : Machine P) (y : StrandId) (ks : List EvKind) :
    Moves home s hs [] [] [] (fun _ => 0) (fun _ => 0) m (m.emit y ks) Θ := by
  refine .still ?_ (Machine.emit_store m y ks) (WalkOrder.emit_walks m y ks) ?_ ?_
  all_goals unfold Machine.emit; split <;> rfl

private theorem claims_facts : ∀ (as : List Access) (m : Machine P),
    SameKinds m (m.noteClaims as) ∧ (∀ o, life (m.noteClaims as) o = life m o) ∧ (∀ o, (m.noteClaims as).outstanding o = m.outstanding o) ∧
      (m.noteClaims as).ended = m.ended ∧ (m.noteClaims as).endedByHost = m.endedByHost
  | [], _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  | a :: as, m => by
    have ih := fun n : Machine P => claims_facts as n
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    split <;> (try split) <;> try exact ih m
    rename_i ob ho
    obtain ⟨kinds, lives, count, ended, source⟩ := ih _
    refine ⟨fun q => (kinds q).trans (kinds_set ho { ob with claims := ob.claims + 1 } rfl q),
      fun q => (lives q).trans (life_keep ho { ob with claims := ob.claims + 1 } rfl q), fun q => (count q).trans ?_, ended, source⟩
    rw [ReleaseTrace.outstanding_set ho]
    split
    · subst q
      simp [Machine.outstanding, ho]
    · rfl

theorem Moves.claims (m : Machine P) (as : List Access) :
    Moves home s hs [] [] [] (fun _ => 0) (fun _ => 0) m (m.noteClaims as) Θ := by
  obtain ⟨kinds, lives, count, ended, source⟩ := claims_facts as m
  exact .objects kinds (fun o => .inl (lives o)) (fun o => by rw [count]) (fun o zero ne => absurd (count o ▸ zero) ne)
    (fun o zero => (count o).trans zero) (Machine.noteClaims_store as m) (WalkOrder.claims_walks as m) ended source

/-- The strand uses up handles it carries. -/
theorem Moves.ends {os : List ObjId} {ps : List Pending} {r : Option Place} (h : Ends m m' os ps r) :
    Moves home s hs [] [] ps (fun o => os.count o) (fun _ => 0) m m' Θ :=
  .objects h.kinds (fun o => .inl (h.lives o)) h.balance h.due
    (fun o zero => Nat.eq_zero_of_add_eq_zero_right ((h.balance o).trans zero)) h.store h.walks h.ended h.source

/-- The strand receives a further handle of an object that has one. -/
theorem Moves.more {ob : Obj} (ho : m.obj? o = some ob) (some_ : ob.handles ≠ 0) :
    Moves home s hs [] [] [] (fun _ => 0) (fun q => [o].count q) m
      (m.setObj o { ob with handles := ob.handles + 1 }) Θ := by
  have count : ∀ q, (m.setObj o { ob with handles := ob.handles + 1 }).outstanding q =
      m.outstanding q + [o].count q := by
    intro q
    rw [ReleaseTrace.outstanding_set ho]
    by_cases eq : q = o
    · subst q
      simp [Machine.outstanding, ho]
    · simp [eq, Ne.symm eq]
  exact .objects (kinds_set ho _ rfl) (fun q => .inl (life_keep ho { ob with handles := ob.handles + 1 } rfl q))
    (fun q => by rw [count]; rfl)
    (fun q zero ne => absurd (Nat.eq_zero_of_add_eq_zero_right ((count q).symm.trans zero)) ne)
    (fun q zero => by
      rw [count, zero]
      have ne : o ≠ q := by
        intro eq
        subst eq
        simp [Machine.outstanding, ho, some_] at zero
      simp [ne])
    rfl rfl rfl rfl

/-- The strand receives a further handle of each object its statement names. -/
theorem Moves.begun {y : StrandId} {os : List ObjId} (h : beginStatements m y os = .ok m') :
    Moves home s hs [] [] [] (fun _ => 0) (fun q => os.count q) m m' Θ := by
  induction os generalizing m with
  | nil =>
    cases h
    exact (Moves.still rfl rfl rfl rfl rfl).weaken (fun _ h => h) (fun _ h => h) fun _ => by simp
  | cons o os ih =>
    simp only [beginStatements] at h
    split at h
    · cases h
    rename_i first
    simp only [beginStatement] at first
    split at first
    · rename_i ob found
      split at first
      · rename_i some_
        cases first
        refine (((Moves.more found (by simpa using some_)).trans (.emit _ _ _)).trans (ih h)).weaken
          (fun _ h => h) (fun _ h => h) fun q => ?_
        show 0 + 0 + 0 + (o :: os).count q = 0 + ([o].count q + 0 + os.count q)
        rw [show o :: os = [o] ++ os from rfl, List.count_append]
        omega
      · cases first
    · cases first

/-- An object is live no longer. -/
theorem Moves.dead {ob : Obj} (ho : m.obj? o = some ob) :
    Moves home s hs [] [] [] (fun _ => 0) (fun _ => 0) m (m.setObj o { ob with live := false }) Θ := by
  have count : ∀ q, (m.setObj o { ob with live := false }).outstanding q = m.outstanding q := by
    intro q
    rw [ReleaseTrace.outstanding_set ho]
    split
    · subst q
      simp [Machine.outstanding, ho]
    · rfl
  exact .objects (kinds_set ho _ rfl) (fun q => by
      rw [life_set ho]
      split
      · exact .inr rfl
      · exact .inl rfl) (fun q => by rw [count]) (fun q zero ne => absurd (count q ▸ zero) ne)
    (fun q zero => (count q).trans zero) rfl rfl rfl rfl

/-- A part that changes the store alone: a state or value of an object either
stays, is the state of an object the strand holds, or stands where one was and
is what the object's walk visits, and a new value is a binding's or an
object's. -/
theorem Moves.store {gone : List ObjId} {new : List ActId} {a b : ObjId → Nat} (objects : m'.objects = m.objects)
    (walks : m'.walks = m.walks) (ended : m'.ended = m.ended) (source : m'.endedByHost = m.endedByHost)
    (count : ∀ o, (storeHandles m.store).count o + a o = (storeHandles m'.store).count o + b o)
    (unique : Unique m.store → Unique m'.store) (active : Active m.store → Active m'.store)
    (acts : ∀ x ∈ m'.store.acts, x ∈ m.store.acts ∨ x ∈ new)
    (others : ∀ x n v, home x.1 ≠ s → x ∉ new → m'.store.root? (.binding x n) = some v →
      m.store.root? (.binding x n) = some v)
    (kept : ∀ x n v, home x.1 ≠ s → x ∉ new → x ∈ m'.store.acts → m.store.root? (.binding x n) = some v →
      m'.store.root? (.binding x n) = some v)
    (state : ∀ (k : ObjKind) o v, m'.store.root? (k.root o) = some v →
      m.store.root? (k.root o) = some v ∨ (k = .shared ∧ o ∈ hs) ∨
        ((m.store.root? (k.root o)).isSome = true ∧ ∃ z, v = .owned z ∧ ∀ w, m.walk? o = some w → Visits (w z) z))
    (states : ∀ o, o ∉ hs → o ∉ gone → Home m.store o → Home m'.store o)
    (plain : ∀ r v, m'.store.root? r = some v →
      m.store.root? r = some v ∨ (∃ a x, r = .binding a x) ∨ ∃ (k : ObjKind) (o : ObjId), r = k.root o)
    (out : StatesHeld m hs) (typed : Θ.holds m.store → Θ.holds m'.store) :
    Moves home s hs gone new [] a b m m' Θ := by
  have same : ∀ o, m'.obj? o = m.obj? o := by simp [Machine.obj?, objects]
  have outs : ∀ o, m'.outstanding o = m.outstanding o := by simp [Machine.outstanding, same]
  have found : ∀ o, m'.walk? o = m.walk? o := by simp [Machine.walk?, walks]
  have lives : ∀ o, life m' o = life m o := by simp [life, same]
  constructor
  · intro o
    have := count o
    rw [outs]
    omega
  · intro r
    refine ⟨fun k o v hv => ?_, fun o w hw => ?_, fun q v hv => ?_, fun o w hw => r.bare o w (by rw [← walks]; exact hw)⟩
    · rw [same]
      rcases state k o v hv with old | ⟨rfl, held⟩ | ⟨was, _⟩
      · exact r.state k o v old
      · exact (out o held).2
      · obtain ⟨z, old⟩ := Option.isSome_iff_exists.mp was
        exact r.state k o z old
    · rw [same]
      exact r.registered o w (by rw [← walks]; exact hw)
    · rcases plain q v hv with old | binding | state
      · exact r.plain q v old
      · exact .inl binding
      · exact .inr (.inl state)
  · exact unique
  · exact active
  · intro o w hw
    rw [found]
    exact hw
  · intro o ob ho
    exact ⟨ob, (same o).trans ho, rfl⟩
  · intro k o w v away hw hv
    rw [found] at hw
    rcases state k o _ hv with old | ⟨_, held⟩ | ⟨_, z, eq, visits⟩
    · exact .inr ⟨hw, old⟩
    · exact absurd held away
    · cases eq
      exact .inl (visits w hw)
  · exact others
  · exact kept
  · exact acts
  · exact states
  · exact fun o _ _ alive => .inl (lives o ▸ alive)
  · exact fun o done => (lives o).trans done
  · intro o zero root
    rw [outs] at zero
    obtain ⟨k, root⟩ := root
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp root
    rcases state k o v hv with old | ⟨_, held⟩ | ⟨was, _⟩
    · exact .inl ⟨zero, .of old⟩
    · exact absurd zero (out o held).1
    · exact .inl ⟨zero, k, was⟩
  · intro o done
    exact ⟨by rw [same]; exact done.1, (outs o).trans done.2⟩
  · exact ended
  · exact source
  · exact typed

/-- A write moves its value out of the strand's hands, and what the place held
into them. -/
theorem Moves.put {gone : List ObjId} {p : Place} {w : Option Held} {t : Store} (unique : Unique m.store)
    (put : m.store.put p w = some t) (out : StatesHeld m hs)
    (here : (∃ a x, p.root = .binding a x ∧ home a.1 = s ∧ a ∈ m.store.acts) ∨ (∃ o ∈ hs, p.root = .state o) ∨
      (w = none ∧ ∃ o ∈ gone, ∃ k : ObjKind, p = ⟨k.root o, []⟩)) (typed : ∀ v, w = some v → Θ.holds m.store → Θ.holds t) :
    Moves home s hs gone [] [] (fun o => heldCount o w) (fun o => heldCount o (m.store.get? p)) m
      { m with store := t } Θ := by
  have count := put_count unique put
  have read : t.get? p = w := StateProof.get?_put_self put
  have acts : t.acts = m.store.acts := FrameStep.put_acts put
  obtain ⟨v, set, _⟩ := put_root_value put
  have other : ∀ r, r ≠ p.root → t.root? r = m.store.root? r := fun r ne => by
    rw [set]
    exact Store.root?_setRoot_other _ _ ne
  have apart : ∀ a x, home a.1 ≠ s → Root.binding a x ≠ p.root := by
    intro a x ne eq
    rcases here with ⟨a', x', eq', mine, _⟩ | ⟨o, _, eq'⟩ | ⟨_, o, _, k, eq'⟩
    · cases eq'.symm.trans eq.symm
      exact ne mine
    · cases eq'.symm.trans eq.symm
    · rw [eq'] at eq
      exact root_binding eq.symm
  refine .store rfl rfl rfl rfl (fun o => (count o).symm) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ out (fun says => ?_)
  rotate_right
  · cases w with
    | none => exact Θ.take put says
    | some v => exact typed v rfl says
  · intro u
    show Unique t
    rw [set]
    exact unique_set u _ _
  · intro u
    show Active t
    rw [set]
    refine u.set v fun a x eq => ?_
    rcases here with ⟨a', x', eq', _, mem⟩ | ⟨o, _, eq'⟩ | ⟨_, o, _, k, eq'⟩
    · cases eq'.symm.trans eq
      exact mem
    · cases eq'.symm.trans eq
    · rw [eq'] at eq
      exact (root_binding eq).elim
  · intro a ha
    exact .inl (acts ▸ ha)
  · intro a x v ne _ root
    have root : t.root? (.binding a x) = some v := root
    rwa [other _ (apart a x ne)] at root
  · intro a x v ne _ _ root
    exact (other _ (apart a x ne)).trans root
  · intro k o v root
    have root : t.root? (k.root o) = some v := root
    by_cases eq : k.root o = p.root
    · rcases here with ⟨a', x', eq', _, _⟩ | ⟨o', held, eq'⟩ | ⟨rfl, o', _, k', rfl⟩
      · exact (root_binding (eq.trans eq')).elim
      · obtain ⟨rfl, rfl⟩ := root_inj (k' := .shared) (eq.trans eq')
        exact .inr (.inl ⟨rfl, held⟩)
      · obtain ⟨rfl, rfl⟩ := root_inj eq
        rw [Store.get?_root, root] at read
        cases read
    · rw [other _ eq] at root
      exact .inl root
  · intro o away off ⟨k, root⟩
    refine ⟨k, ?_⟩
    show (t.root? (k.root o)).isSome = true
    rw [other]
    · exact root
    · intro eq
      rcases here with ⟨a', x', eq', _, _⟩ | ⟨o', held, eq'⟩ | ⟨_, o', mem, k', rfl⟩
      · exact root_binding (eq.trans eq')
      · obtain ⟨_, rfl⟩ := root_inj (k' := .shared) (eq.trans eq')
        exact away held
      · obtain ⟨_, rfl⟩ := root_inj eq
        exact off mem
  · intro r v root
    have root : t.root? r = some v := root
    by_cases eq : r = p.root
    · right
      rw [eq]
      rcases here with ⟨a, x, eq, _, _⟩ | ⟨o, _, eq⟩ | ⟨_, o, _, k, eq⟩
      · exact .inl ⟨a, x, eq⟩
      · exact .inr ⟨.shared, o, eq⟩
      · exact .inr ⟨k, o, by rw [eq]⟩
    · rw [other _ eq] at root
      exact .inl root

/-- The root a write by a lifecycle step reaches. -/
theorem write_root {t : Store} {held : List ObjId} {p : Place}
    (h : ({kind := .write, place := p} : Access).defined t held = true) :
    (∃ a x, p.root = .binding a x ∧ a ∈ t.acts) ∨ ∃ o ∈ held, p.root = .state o := by
  have hx := (Bool.and_eq_true_iff.mp h).2
  have he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have ha := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).1
  cases hr : p.root <;> simp [Access.admitted, hr] at hx
  · exact .inl ⟨_, _, rfl, by simpa [Store.rootExists, hr] using ha⟩
  · exact .inr ⟨_, hx, rfl⟩

theorem Moves.write {y : StrandId} {held : List ObjId} {d : Place} {v : Held} (unique : Unique m.store)
    (ok : lifecycleWrite m y held d v = .ok m') (out : StatesHeld m hs)
    (sub : ∀ o ∈ held, o ∈ hs) (mine : ∀ a x, d.root = .binding a x → a ∈ m.store.acts → home a.1 = s)
    (typed : ∀ t, m.store.put d (some v) = some t → Θ.holds m.store → Θ.holds t) :
    Moves home s hs [] [] [] (fun o => v.handleList.count o) (fun o => heldCount o (m.store.get? d)) m m' Θ := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t hd hp
    cases ok
    have here : (∃ a x, d.root = .binding a x ∧ home a.1 = s ∧ a ∈ m.store.acts) ∨ (∃ o ∈ hs, d.root = .state o) ∨
        (some v = none ∧ ∃ o ∈ ([] : List ObjId), ∃ k : ObjKind, d = ⟨k.root o, []⟩) := by
      rcases write_root hd with ⟨a, x, eq, mem⟩ | ⟨o, mem, eq⟩
      · exact .inl ⟨a, x, eq, mine a x eq mem, mem⟩
      · exact .inr (.inl ⟨o, sub o mem, eq⟩)
    exact ((Moves.put unique hp out here fun _ eq => by cases eq; exact typed t hp).trans (.emit _ _ _)).weaken (fun _ h => h) (fun _ h => h) fun o => by
      show heldCount o (some v) + 0 + heldCount o (m.store.get? d) = v.handleList.count o + (heldCount o (m.store.get? d) + 0)
      rfl
  · cases ok

/-- An activation without release work leaves the store. -/
theorem held_clean {t : Store} (unique : Unique t) {a : ActId}
    (h : ∀ x v, t.root? (.binding a x) = some v → v.releaseWork = false) :
    (t.held a []).any Held.releaseWork = false := by
  refine List.any_eq_false.mpr fun v hv => ?_
  obtain ⟨⟨r, w⟩, mem, eq⟩ := List.mem_filterMap.mp hv
  have root := Store.root?_of_mem unique mem
  cases r with
  | binding b x =>
    by_cases same : b = a
    · subst b
      simp at eq
      subst w
      simp [h x v root]
    · simp [same] at eq
  | _ => simp at eq

/-- The bindings of an activation whose values own nothing. -/
theorem clean_held {t : Store} {a : ActId} (h : (t.held a []).any Held.releaseWork = false) {x : String} {v : Held}
    (root : t.root? (.binding a x) = some v) : v.releaseWork = false := by
  have mem : v ∈ t.held a [] :=
    List.mem_filterMap.mpr ⟨(.binding a x, v), StrandLocal.mem_of_root? root, by simp⟩
  simpa using List.any_eq_false.mp h v mem

private theorem drops_store : ∀ (as : List ActId) (t : Store), Unique t →
    (∀ a ∈ as, ∀ x v, t.root? (.binding a x) = some v → v.releaseWork = false) →
    storeHandles (as.foldl Store.dropActivation t) = storeHandles t ∧
      Unique (as.foldl Store.dropActivation t) ∧ (Active t → Active (as.foldl Store.dropActivation t)) ∧
      (∀ a ∈ (as.foldl Store.dropActivation t).acts, a ∈ t.acts) ∧
      (∀ r v, (as.foldl Store.dropActivation t).root? r = some v → t.root? r = some v) ∧
      ∀ r, (∀ a x, r = .binding a x → a ∈ (as.foldl Store.dropActivation t).acts) →
        (as.foldl Store.dropActivation t).root? r = t.root? r
  | [], _, u, _ => ⟨rfl, u, id, fun _ h => h, fun _ _ h => h, fun _ _ => rfl⟩
  | a :: as, t, u, h => by
    have back : ∀ r v, (t.dropActivation a).root? r = some v → t.root? r = some v :=
      fun _ _ h => Store.root?_of_dropActivation h
    obtain ⟨count, unique, active, acts, roots, stay⟩ := drops_store as (t.dropActivation a) (drop_unique u a)
      fun b hb x v root => h b (List.mem_cons_of_mem _ hb) x v (back _ _ root)
    refine ⟨count.trans (drop_handles (held_clean u (h a List.mem_cons_self))), unique,
      fun act => active (drop_active act a), fun b hb => (FrameStep.mem_drop.mp (acts b hb)).1,
      fun r v root => back r v (roots r v root), fun r here => (stay r here).trans ?_⟩
    exact FrameStep.root?_drop_other _ _ fun n eq => (FrameStep.mem_drop.mp (acts a (here a n eq))).2 rfl

theorem Moves.drops {as : List ActId} (unique : Unique m.store) (out : StatesHeld m hs)
    (h : ∀ a ∈ as, ∀ x v, m.store.root? (.binding a x) = some v → v.releaseWork = false) :
    Moves home s hs [] [] [] (fun _ => 0) (fun _ => 0) m (m.dropActivations as) Θ := by
  obtain ⟨count, unique', active, acts, roots, stay⟩ := drops_store as m.store unique h
  refine .store rfl rfl rfl rfl (fun o => ?_) (fun _ => unique') active (fun a ha => .inl (acts a ha))
    (fun _ _ _ _ _ root => roots _ _ root)
    (fun a x v _ _ here root => (stay _ fun b y eq => (Root.binding.inj eq).1 ▸ here).trans root)
    (fun _ _ _ root => .inl (roots _ _ root))
    (fun _ _ _ => Home.same fun k => stay (k.root _) fun _ _ eq => (root_binding eq).elim)
    (fun _ _ root => .inl (roots _ _ root)) out (Θ.less roots)
  show (storeHandles m.store).count o + 0 = (storeHandles (as.foldl Store.dropActivation m.store)).count o + 0
  rw [count]

theorem Moves.drop {a : ActId} (unique : Unique m.store) (out : StatesHeld m hs)
    (h : ∀ x v, m.store.root? (.binding a x) = some v → v.releaseWork = false) :
    Moves home s hs [] [] [] (fun _ => 0) (fun _ => 0) m (m.dropActivation a) Θ :=
  Moves.drops (as := [a]) unique out fun b hb => by rw [List.mem_singleton.mp hb]; exact h

/-- The arguments of a new activation leave the strand's hands. -/
theorem Moves.args {a : ActId} {args : List (String × Held)} (unique : Unique m.store) (active : Active m.store)
    (fresh : a ∉ m.store.acts) (names : (args.map Prod.fst).Nodup) (out : StatesHeld m hs)
    (typed : Θ.holds m.store → Θ.holds (bindArgs m.store a args)) :
    Moves home s hs [] [a] [] (fun o => (args.flatMap fun x => x.2.handleList).count o) (fun _ => 0) m
      { m with store := bindArgs m.store a args } Θ := by
  obtain ⟨installed, acts⟩ := bind_args (args := args) active unique fresh names
  have roots := (FrameStep.bindArgs_roots m.store a args).2
  refine .store rfl rfl rfl rfl (fun o => (installed.count o).symm) (fun _ => ?_) (fun _ => installed.active)
    (fun b hb => ?_) (fun b n v _ fresh root => ?_) (fun b n v _ fresh _ root => ?_) (fun k o v root => ?_)
    (fun o _ _ => Home.same fun k => ?_) (fun r v root => ?_) out typed
  · exact bind_unique unique _ _
  · have hb : b ∈ (bindArgs m.store a args).acts := hb
    rw [acts] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inr List.mem_cons_self
    · exact .inl hb
  · exact (roots _ fun x eq => fresh (by rw [(Root.binding.inj eq).1]; exact List.mem_cons_self)).symm.trans root
  · exact (roots _ fun x eq => fresh (by rw [(Root.binding.inj eq).1]; exact List.mem_cons_self)).trans root
  · exact .inl ((roots (k.root o) fun x eq => root_binding eq).symm.trans root)
  · exact roots (k.root o) fun x eq => root_binding eq
  · cases r with
    | binding b n => exact .inr (.inl ⟨b, n, rfl⟩)
    | _ => exact .inl ((roots _ (by intro x eq; cases eq)).symm.trans root)

/-- The machine with a new object of kind `k`, before its handle is written. -/
def created (m : Machine P) (k : ObjKind) (o : ObjId) (w : Owned → List ObjId) (v : Owned) : Machine P :=
  { m with store := m.store.setRoot (k.root o) (some (.owned v)),
           objects := m.objects ++ [(o, {kind := k, handles := 1})],
           walks := m.walks ++ [(o, w)] }

/-- A creation moves the state or value into the store and leaves the strand
its handle. -/
theorem Moves.create {k : ObjKind} {w : Owned → List ObjId} {v : Owned} (unique : Unique m.store) (registry : Registry m)
    (fresh : ∀ ob, (o, ob) ∉ m.objects) (visits : Visits (w v) v) (bare : ∀ u : Owned, u.handles = [] → w u = [])
    (typed : Θ.holds m.store → Θ.holds (m.store.setRoot (k.root o) (some (.owned v)))) :
    Moves home s hs [] [] [] (fun q => v.handles.count q) (fun q => [o].count q) m (created m k o w v) Θ := by
  have ho : m.obj? o = none := by
    have none_ : m.objects.find? (·.1 == o) = none := by
      refine List.find?_eq_none.mpr fun x hx => ?_
      obtain ⟨q, ob⟩ := x
      simp only [beq_iff_eq]
      intro eq
      subst q
      exact fresh ob hx
    simp [Machine.obj?, none_]
  have empty : ∀ k' : ObjKind, m.store.root? (k'.root o) = none := by
    intro k'
    cases he : m.store.root? (k'.root o) with
    | none => rfl
    | some a =>
      obtain ⟨_, there, _⟩ := registry.state k' o a he
      rw [ho] at there
      cases there
  have root := empty k
  have unused : ∀ u, (o, u) ∉ m.walks := by
    intro u hu
    have := registry.registered o u hu
    simp [ho] at this
  have obj : ∀ q, (created m k o w v).obj? q =
      if q = o then some {kind := k, handles := 1} else m.obj? q :=
    fun q => ReleaseTrace.lookup_new _ _ q _ fresh
  have walk : ∀ q, (created m k o w v).walk? q = if q = o then some w else m.walk? q :=
    fun q => ReleaseTrace.lookup_new _ _ q _ unused
  have state : (created m k o w v).store.root? (k.root o) = some (.owned v) := Store.root?_setRoot_self _ _ _
  have older : ∀ (k' : ObjKind) q, (k' = k → q ≠ o) →
      (created m k o w v).store.root? (k'.root q) = m.store.root? (k'.root q) := fun k' q ne =>
    Store.root?_setRoot_other _ _ fun eq => ne (root_inj eq).1 (root_inj eq).2
  have homes : ∀ q, q ≠ o → ∀ k' : ObjKind, (created m k o w v).store.root? (k'.root q) = m.store.root? (k'.root q) :=
    fun q ne k' => older k' q fun _ => ne
  -- the new object has no root but the one of its kind
  have only : ∀ (k' : ObjKind) x, (created m k o w v).store.root? (k'.root o) = some x → k' = k := by
    intro k' x hx
    refine Classical.byContradiction fun ne => ?_
    rw [older k' o fun eq => (ne eq).elim, empty] at hx
    cases hx
  have outs : ∀ q, (created m k o w v).outstanding q = m.outstanding q + [o].count q := by
    intro q
    by_cases he : q = o
    · subst q
      simp [Machine.outstanding, obj, ho]
    · simp [Machine.outstanding, obj, he, Ne.symm he]
  have binding : ∀ a x, (created m k o w v).store.root? (.binding a x) = m.store.root? (.binding a x) :=
    fun a x => Store.root?_setRoot_other _ _ fun eq => root_binding eq.symm
  constructor
  · intro q
    have count := set_count unique (k.root o) (some (.owned v)) q
    rw [root, show heldCount q none = 0 from rfl, Nat.add_zero] at count
    have count : (storeHandles (created m k o w v).store).count q =
      (storeHandles m.store).count q + v.handles.count q := count
    rw [outs, count]
    omega
  · intro _
    refine ⟨fun k' q x hx => ?_, fun q u hu => ?_, fun r x hx => ?_, fun q u hu => ?_⟩
    · rw [obj]
      by_cases eq : q = o
      · subst eq
        exact ⟨_, ite_eq_left rfl, (only k' x hx).symm⟩
      · rw [ite_eq_right eq]
        rw [homes q eq] at hx
        exact registry.state k' q x hx
    · rw [obj]
      split
      · rfl
      · rename_i ne
        rcases List.mem_append.mp hu with mem | mem
        · exact registry.registered q u mem
        · cases List.mem_singleton.mp mem
          exact (ne rfl).elim
    · by_cases eq : r = k.root o
      · exact .inr (.inl ⟨k, o, eq⟩)
      · exact registry.plain r x ((Store.root?_setRoot_other _ _ eq).symm.trans hx)
    · rcases List.mem_append.mp hu with mem | mem
      · exact registry.bare q u mem
      · cases List.mem_singleton.mp mem
        exact bare
  · exact fun _ => unique_set unique _ _
  · exact fun active => active.set _ fun a x eq => (root_binding eq).elim
  · intro q u hu
    rw [walk]
    split
    · rename_i eq
      subst q
      unfold Machine.walk? at hu
      obtain ⟨x, hx, eq⟩ := Option.map_eq_some_iff.mp hu
      have key : x.1 = o := by simpa using List.find?_some hx
      obtain ⟨q', y⟩ := x
      have key : q' = o := key
      subst key
      exact absurd (List.mem_of_find?_eq_some hx) (unused y)
    · exact hu
  · intro q ob hq
    have ne : q ≠ o := by
      intro eq
      rw [eq, ho] at hq
      cases hq
    exact ⟨ob, by rw [obj, ite_eq_right ne]; exact hq, rfl⟩
  · intro k' q u x _ hu hx
    rw [walk] at hu
    by_cases eq : q = o
    · subst eq
      obtain rfl := only k' _ hx
      rw [ite_eq_left rfl] at hu
      rw [state] at hx
      cases hu
      cases hx
      exact .inl visits
    · rw [ite_eq_right eq] at hu
      rw [homes q eq] at hx
      exact .inr ⟨hu, hx⟩
  · intro a x u _ _ hx
    rwa [binding] at hx
  · intro a x u _ _ _ hx
    rwa [binding]
  · intro a ha
    exact .inl (by rwa [created, FrameStep.setRoot_acts] at ha)
  · intro q _ _ home
    by_cases eq : q = o
    · subst eq
      exact .of state
    · exact home.same (homes q eq)
  · intro q _ _ alive
    by_cases eq : q = o
    · subst eq
      exact .inr (.of state)
    · left
      rw [life, obj, ite_eq_right eq] at alive
      exact alive
  · intro q done
    have ne : q ≠ o := by
      intro eq
      rw [life, eq, ho] at done
      cases done
    rw [life, obj, ite_eq_right ne]
    exact done
  · intro q zero present
    rw [outs] at zero
    by_cases eq : q = o
    · subst q
      simp at zero
    · exact .inl ⟨Nat.eq_zero_of_add_eq_zero_right zero, present.same fun k' => (homes q eq k').symm⟩
  · intro q ⟨here, zero⟩
    have ne : q ≠ o := by
      intro eq
      rw [eq, ho] at here
      cases here
    exact ⟨by rw [obj, ite_eq_right ne]; exact here, by rw [outs, zero]; simp [Ne.symm ne]⟩
  · rfl
  · rfl
  · exact typed

theorem Moves.setStrand (m : Machine P) (y : Strand P) :
    Moves home s hs [] [] [] (fun _ => 0) (fun _ => 0) m (m.setStrand y) Θ := .still rfl rfl rfl rfl rfl

theorem Moves.setStrands (m : Machine P) (ys : List (Strand P)) :
    Moves home s hs [] [] [] (fun _ => 0) (fun _ => 0) m { m with strands := ys } Θ := .still rfl rfl rfl rfl rfl

theorem Moves.setCounts (m : Machine P) (y : StrandId) (c : Counts) :
    Moves home s hs [] [] [] (fun _ => 0) (fun _ => 0) m (m.setCounts y c) Θ := .still rfl rfl rfl rfl rfl

end HandleMoves
end Kernel
