module

public import Whitefoot.CopyNames
public import Whitefoot.DescribeProof.KnownReferents.Expressions
public import Whitefoot.DescribeProof.PlacePaths
public import Whitefoot.DescribeProof.SlotNames

/-!
# What a source row makes a new reference refer to (part L8, #2350)

A row forms a reference of a binding only at a borrow whose place takes no
referent step. A place that takes one is reached through a value the store
holds, and so is each key set that value carries. `Only R v` says that `v`
names no binding but those `R` admits, none of them a private launch argument
(`Readable`). Executed from a store whose other slots hold such values, a row of
the form `Forms` leaves such a store and passes on such values, whatever its
reads return (`Forms.run`). A launch argument itself is never read by a row.
No name of a place it reads or writes, and none a new activation is given, is
that of an opened state, which the symbolic code keeps for itself. So a row
makes no slot under one either.

The walk over operands carries the one binding a place starts at beside `R`
until a referent step drops it (`Base`). What a borrow owes is then a fact of
its tree and the scope alone (`AtomOk`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RowTargets

variable {P : Type} {Y : P → Prop} {act : ActId} {R M : ActId → String → Prop} {W : Place → Prop}

/-! ## Values -/

/-- No name of a private launch argument, nor of an opened state. -/
structure ArgFree (n : String) : Prop where
  input : ∀ z, "%arg." ++ z ≠ n
  opened : namesOpened n = false

/-- No private launch argument. The caller of the first activation is never
launched, so its bindings are none, whatever they are called. None has an
opened state's name. -/
structure Readable (a : ActId) (n : String) : Prop where
  input : a = ([], 0) ∨ ∀ z, "%arg." ++ z ≠ n
  opened : namesOpened n = false

theorem ArgFree.readable {a : ActId} {n : String} (h : ArgFree n) : Readable a n := ⟨.inr h.input, h.opened⟩

theorem Readable.free {a : ActId} {n : String} (h : Readable a n) (later : a ≠ ([], 0)) : ArgFree n :=
  ⟨h.input.resolve_left later, h.opened⟩

def RootFree (p : Place) : Prop := ∀ a n, p.root = .binding a n → Readable a n

def RootOk (M : ActId → String → Prop) (p : Place) : Prop :=
  ∀ a n, p.root = .binding a n → Readable a n ∧ M a n

def Only (M : ActId → String → Prop) (h : Held) : Prop := ∀ p ∈ h.places, RootOk M p

theorem RootFree.unopened {p : Place} (h : RootFree p) : p.Unopened := fun a n is => (h a n is).opened

theorem RootFree.of_root {p q : Place} (e : q.root = p.root) (h : RootFree p) : RootFree q :=
  fun a n is => h a n (e.symm.trans is)

theorem RootOk.of_root {p q : Place} (e : q.root = p.root) (h : RootOk M p) : RootOk M q :=
  fun a n is => h a n (e.symm.trans is)

theorem RootOk.free {p : Place} (h : RootOk M p) : RootFree p := fun a n is => (h a n is).1

theorem Only.mono {h : Held} (only : Only R h) (sub : ∀ a n, R a n → M a n) : Only M h :=
  fun p hp a n is => ⟨(only p hp a n is).1, sub a n (only p hp a n is).2⟩

theorem owned_only (v : Owned) : Only M (.owned v) := by
  intro p hp
  rw [FrameReach.owned_places] at hp
  cases hp

theorem ref_only {q : Place} {ks : List Place} (h : RootOk M q) (hks : ∀ p ∈ ks, RootOk M p) :
    Only M (.ref q ks) := by
  intro p hp
  rcases ref_places.mp hp with rfl | hp
  · exact h
  · exact hks p hp

theorem Only.place {q : Place} {ks : List Place} (h : Only M (.ref q ks)) : RootOk M q :=
  h q (ref_places.mpr (.inl rfl))

theorem Only.keys {h : Held} (only : Only M h) : ∀ p ∈ h.selectors, RootOk M p := by
  intro p hp
  cases h with
  | owned v => cases hp
  | ref q ks => exact only p (ref_places.mpr (.inr hp))
  | range b es ks => exact only p (range_places.mpr (.inr (.inr hp)))

theorem cut_only {b : RunBase} {es ks : List Place} (h : Only M (.range b es ks)) (i j : Nat) :
    Only M (.range b ((es.drop i).take j) ks) := by
  intro p hp
  rcases range_places.mp hp with hp | hp
  · exact h p (range_places.mpr (.inl (List.mem_of_mem_drop (List.mem_of_mem_take hp))))
  · exact h p (range_places.mpr (.inr hp))

theorem slots_only {q : Place} {ks : List Place} (h : Only M (.ref q ks)) (sub : Subscript) (hd cap : Nat)
    (offs : List Nat) : Only M (.range q.run (slotPlaces sub q hd cap offs) ks) := by
  intro p hp
  rcases range_places.mp hp with hp | rfl | hp
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    exact RootOk.of_root (p := q) rfl h.place
  · exact h.place
  · exact h.keys p hp

theorem deref_only {h : Held} {sel : DerefSel} {q : Place}
    (e : derefStep h sel = some (.inl q)) (only : Only M h) : RootOk M q := by
  unfold derefStep at e
  split at e
  · cases e
    exact only.place
  · obtain ⟨p, at_, eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    exact only _ (range_places.mpr (.inl (List.mem_of_getElem? at_)))
  · cases e
  · cases e

theorem keyed {p : KeyedPlace} {q : Place} (e : q.root = p.place.root) (h : Only M p.borrowed) :
    Only M (KeyedPlace.borrowed ⟨q, p.keys⟩) :=
  ref_only (RootOk.of_root e (Only.place h)) (Only.keys h)

theorem deref_keyed {h : Held} {sel : DerefSel} {q : Place}
    (e : derefStep h sel = some (.inl q)) (only : Only M h) :
    Only M (KeyedPlace.borrowed ⟨q, h.selectors⟩) :=
  ref_only (deref_only e only) only.keys

/-- A value that names only what `N` admits where `C` holds. -/
theorem under {C : Prop} {h : Held} (free : ∀ p ∈ h.places, RootFree p) (ok : C → Only R h) :
    Only (fun a n => R a n ∨ ¬ C) h := by
  by_cases c : C
  · exact (ok c).mono fun _ _ => .inl
  · exact fun p hp a n is => ⟨free p hp a n is, .inr c⟩

theorem Only.meets {C : Prop} {h : Held} (only : Only (fun a n => R a n ∨ ¬ C) h) (c : C) : Only R h :=
  only.mono fun _ _ o => o.elim id fun no => absurd c no

/-! ## Rows -/

/-- A row that writes and passes on only values `R` admits, whatever such
values its reads give. It reads no private argument, unless what it does next
is the same for each value (`any`). It writes only places `W` admits, none of
them under an opened state's name, and ends in no control that makes one
(`Control.Unopened`). -/
inductive Forms (Y : P → Prop) (R : ActId → String → Prop) (W : Place → Prop) : Row P → Prop where
  | outside (why : String) : Forms Y R W (.outside why)
  | read {p : Place} {k : Held → Row P} : RootFree p → (∀ h : Held, Only R h → Forms Y R W (k h)) →
      Forms Y R W (.read p k)
  | any {p : Place} {k : Held → Row P} : (∀ h : Held, Forms Y R W (k h)) → Forms Y R W (.read p k)
  | consume {p : Place} {mark : Bool} {k : Held → Row P} : RootFree p →
      (∀ h : Held, Only R h → Forms Y R W (k h)) → Forms Y R W (.consume p k mark)
  | write {p : Place} {v : Held} {n : Row P} : p.Unopened → W p → Only R v → Forms Y R W n →
      Forms Y R W (.write p v n)
  | finish {c : Control P} : c.Unopened Y → (∀ v ∈ c.passes, Only R v) → Forms Y R W (.finish c)

/-- Every slot but a private argument's holds a value `R` admits. -/
def StoreOnly (R : ActId → String → Prop) (s : Store) : Prop :=
  ∀ r h, s.root? r = some h → (∀ a n, r = .binding a n → Readable a n) → Only R h

theorem StoreOnly.get {s : Store} (h : StoreOnly R s) {p : Place} {x : Held} (free : RootFree p)
    (e : s.get? p = some x) :
    Only R x := by
  unfold Store.get? at e
  split at e
  · exact h _ _ e free
  · obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp e
    exact owned_only v
  · cases e

theorem StoreOnly.put {s t : Store} (h : StoreOnly R s) {p : Place} {w : Option Held}
    (e : s.put p w = some t) (ok : ∀ v, w = some v → Only R v) : StoreOnly R t := by
  have quiet : FrameReach.Quiet (Only R) s t := .put e fun v eq _ => ok v eq
  intro r x found free
  by_cases none_ : x.places = []
  · intro p hp
    rw [none_] at hp
    cases hp
  · exact (quiet.refs r x found none_).elim (fun old => h r x old free) id

/-- Each reference among the records selects, and is supported by, places `R` admits. -/
def BindsOnly (R : ActId → String → Prop) (es : List RowEvent) : Prop :=
  ∀ q ts b, RowEvent.refBind q ts b ∈ es → ∀ p, p ∈ ts ∨ p ∈ b.places → RootOk R p

theorem BindsOnly.nil : BindsOnly R [] := fun _ _ _ no => nomatch no

theorem BindsOnly.access {acc : List RowEvent} (old : BindsOnly R acc) (a : Access) (v : Option Held) :
    BindsOnly R (acc ++ [.access a v]) := fun q ts b mem => by
  rcases List.mem_append.mp mem with mem | mem
  · exact old q ts b mem
  · cases List.mem_singleton.mp mem

theorem BindsOnly.write {acc : List RowEvent} (old : BindsOnly R acc) (a : Access) (p : Place) {v : Held}
    (only : Only R v) : BindsOnly R (acc ++ RowEvent.ofWrite a p v) := fun q ts b mem => by
  rcases List.mem_append.mp mem with mem | mem
  · exact old q ts b mem
  · unfold RowEvent.ofWrite at mem
    split at mem
    · rename_i us _ targets
      rcases List.mem_cons.mp mem with no | mem
      · cases no
      · cases List.mem_singleton.mp mem
        intro x hx
        refine only x (List.mem_append.mpr (hx.imp_left fun h => ?_))
        rw [targets]
        exact h
    · cases List.mem_singleton.mp mem

theorem Forms.run {r : StrandReach} {row : Row P} (straight : r.redirect = []) (made : Forms Y R W row) :
    ∀ (s : Store) (acc : List RowEvent) (t : Store) (es : List RowEvent) (ctl : Control P), StoreOnly R s →
      execRow r row s acc = .ok t es ctl → StoreOnly R t ∧ (∀ v ∈ ctl.passes, Only R v) ∧ ctl.Unopened Y ∧
        (∀ X, SlotsUnopened X s → SlotsUnopened X t) ∧
        (∀ q ts b, RowEvent.refBind q ts b ∈ es → RowEvent.refBind q ts b ∈ acc ∨ W ⟨q, []⟩) ∧
        (BindsOnly R acc → BindsOnly R es) := by
  have seen : ∀ {p : Place}, RootFree p → RootFree (p.redirectBy r.redirect) := fun free => by
    rw [straight]
    exact free
  have kept : ∀ {p : Place}, p.Unopened → (p.redirectBy r.redirect).Unopened := fun ok => by
    rw [straight]
    exact ok
  have older : ∀ {acc : List RowEvent} {a : Access} {w : Option Held} {q : Root} {ts : List Place} {b : RefSupport},
      RowEvent.refBind q ts b ∈ acc ++ [.access a w] → RowEvent.refBind q ts b ∈ acc := fun mem =>
    (List.mem_append.mp mem).resolve_right fun new => nomatch List.mem_singleton.mp new
  induction made with
  | outside why =>
    intro s acc t es ctl _ ran
    cases ran
  | read free _ ih =>
    intro s acc t es ctl hs
    simp only [execRow]
    split
    · rename_i v _ got
      intro ran
      obtain ⟨only, values, good, slots, binds, admitted⟩ := ih v (hs.get (seen free) got) _ _ _ _ _ hs ran
      exact ⟨only, values, good, slots, fun q ts b mem => (binds q ts b mem).imp_left older,
        fun old => admitted (old.access _ _)⟩
    · intro no
      cases no
  | any _ ih =>
    intro s acc t es ctl hs
    simp only [execRow]
    split
    · rename_i v _ _
      intro ran
      obtain ⟨only, values, good, slots, binds, admitted⟩ := ih v _ _ _ _ _ hs ran
      exact ⟨only, values, good, slots, fun q ts b mem => (binds q ts b mem).imp_left older,
        fun old => admitted (old.access _ _)⟩
    · intro no
      cases no
  | consume free _ ih =>
    intro s acc t es ctl hs
    simp only [execRow]
    split
    · rename_i v u _ got put
      intro ran
      obtain ⟨only, values, good, slots, binds, admitted⟩ := ih v (hs.get (seen free) got) _ _ _ _ _
        (hs.put put (by intro _ e; cases e)) ran
      exact ⟨only, values, good, fun X hx => slots X (hx.put put fun no => absurd rfl no),
        fun q ts b mem => (binds q ts b mem).imp_left older, fun old => admitted (old.access _ _)⟩
    · intro no
      cases no
  | @write p v n named admits val _ ih =>
    intro s acc t es ctl hs
    simp only [execRow]
    split
    · rename_i u _ put
      intro ran
      obtain ⟨only, values, good, slots, binds, admitted⟩ := ih _ _ _ _ _ (hs.put put (by intro _ e; cases e; exact val)) ran
      refine ⟨only, values, good, fun X hx => slots X (hx.put put fun _ => kept named), fun q ts b mem => ?_,
        fun old => admitted (old.write _ _ val)⟩
      refine (binds q ts b mem).elim (fun mem => ?_) .inr
      rcases List.mem_append.mp mem with old | new
      · exact .inl old
      right
      obtain ⟨root, path⟩ := p
      rw [straight] at new
      change _ ∈ RowEvent.ofWrite _ ⟨root, path⟩ v at new
      unfold RowEvent.ofWrite at new
      split at new
      · rename_i whole _
        have whole : path = [] := whole
        subst whole
        rcases List.mem_cons.mp new with no | new
        · cases no
        · cases List.mem_singleton.mp new
          exact admits
      · cases List.mem_singleton.mp new
    · intro no
      cases no
  | finish good passes =>
    intro s acc t es ctl hs ran
    cases ran
    exact ⟨hs, passes, good, fun _ hx => hx, fun _ _ _ => .inl, id⟩

/-! ## What a borrow owes -/

variable {prm : RowParams} {src : Source} {scope : List (String × String)} {N : String → Prop}

/-- No name of the scope is a private argument's or an opened state's. -/
def ScopeFree (scope : List (String × String)) : Prop := ∀ x n, List.lookup x scope = some n → ArgFree n

/-- The binding a place starts at, where it takes no referent step. -/
def Base (scope : List (String × String)) (p : Tree) (n : String) : Prop :=
  ∃ x ss, p.kids = .node "pbase" [.leaf x] :: ss ∧ ss.any isReferentStep = false ∧
    List.lookup x.text scope = some n

def PlaceOk (scope : List (String × String)) (N : String → Prop) (p : Tree) : Prop := ∀ n, Base scope p n → N n

def RunOk (scope : List (String × String)) (N : String → Prop) (r : RunBorrow) : Prop :=
  r.holder = none → PlaceOk scope N r.base

/-- What the operand of a borrow owes, by the place its row takes. -/
def BorrowOk (prm : RowParams) (src : Source) (scope : List (String × String)) (N : String → Prop)
    (p : Tree) : Prop :=
  match runBorrow? p with
  | some r => RunOk scope N r
  | none =>
    match entriesBorrow? (prm.key src) p with
    | some (m, set) => PlaceOk scope N m ∧ PlaceOk scope N set
    | none =>
      match descriptorBorrow? (prm.storage src) p with
      | some d => PlaceOk scope N d.base
      | none => PlaceOk scope N p

/-- An atom whose borrow, if it is one, starts at a binding `N` admits unless
it takes a referent step, and so does the key set that selects its entries. -/
def AtomOk (prm : RowParams) (src : Source) (scope : List (String × String)) (N : String → Prop)
    (a : Tree) : Prop :=
  ∀ w p, a.kids = [.node "borrow_expr" [w, p]] → p.prod = "place" ∧ PlaceOk scope N p ∧
    ∀ m set, entriesBorrow? (prm.key src) p = some (m, set) → PlaceOk scope N set

theorem plain_two {s a b : Tree} {l : List Tree} (h : s.kids = a :: b :: l) : isReferentStep s = false := by
  unfold isReferentStep
  rw [h]
  cases a <;> rfl

/-- A place with one more step that is no referent step starts where the
shorter one does. -/
theorem drop_ok {p l : Tree} {pr : String} (last : p.kids.getLast? = some l) (plain : isReferentStep l = false)
    (ok : PlaceOk scope N p) : PlaceOk scope N (.node pr p.kids.dropLast) := by
  rintro n ⟨x, ss, kids, none_, look⟩
  have kids : p.kids.dropLast = .node "pbase" [.leaf x] :: ss := kids
  obtain ⟨before, shape⟩ := List.getLast?_eq_some_iff.mp last
  rw [shape, List.dropLast_concat] at kids
  refine ok n ⟨x, ss ++ [l], ?_, ?_, look⟩
  · rw [shape, kids] <;> rfl
  · rw [List.any_append, none_, List.any_cons, plain] <;> rfl

theorem run_ok {p : Tree} {r : RunBorrow} (run : runBorrow? p = some r) (ok : PlaceOk scope N p) : RunOk scope N r := by
  intro _
  unfold runBorrow? at run
  obtain ⟨last, at_, run⟩ := Option.bind_eq_some_iff.mp run
  split at run
  · next kids =>
    obtain ⟨tail, _, run⟩ := Option.bind_eq_some_iff.mp run
    split at run
    · cases run
      exact drop_ok at_ (plain_two kids) ok
    · cases run
  · cases run

theorem entries_ok {key : Tree → Option KeyOffset} {p m set : Tree} (chosen : entriesBorrow? key p = some (m, set))
    (ok : PlaceOk scope N p) : PlaceOk scope N m := by
  unfold entriesBorrow? at chosen
  obtain ⟨⟨m', s, q⟩, placed, chosen⟩ := Option.bind_eq_some_iff.mp chosen
  dsimp only at chosen
  split at chosen
  · cases chosen
    unfold placedLast? at placed
    split at placed
    · next last at_ =>
      split at placed
      · next kids =>
        cases placed
        exact drop_ok at_ (plain_two kids) ok
      · cases placed
    · cases placed
  · cases chosen

private theorem guard_bind {A : Type} {c : Prop} [Decidable c] {k : Unit → Option A} {x : A}
    (h : (guard c : Option Unit).bind k = some x) : k () = some x := by
  by_cases yes : c
  · simpa [guard, yes] using h
  · have h : (guard c : Option Unit).bind k = some x := h
    rw [guard, ite_eq_right yes] at h
    cases h

theorem descriptor_ok {cells : Tree → Option SelectorCells} {p : Tree} {d : DescriptorBorrow}
    (chosen : descriptorBorrow? cells p = some d) (ok : PlaceOk scope N p) : PlaceOk scope N d.base := by
  unfold descriptorBorrow? at chosen
  obtain ⟨last, at_, chosen⟩ := Option.bind_eq_some_iff.mp chosen
  dsimp only at chosen
  split at chosen
  · next kids =>
    have chosen := guard_bind chosen
    obtain ⟨_, _, chosen⟩ := Option.bind_eq_some_iff.mp chosen
    have chosen := guard_bind chosen
    cases chosen
    exact drop_ok at_ (plain_two kids) ok
  · next kids =>
    have chosen := guard_bind chosen
    have shorter := drop_ok (pr := p.prod) at_ (plain_two kids) ok
    split at chosen
    · cases chosen
      exact shorter
    · obtain ⟨pages, above, chosen⟩ := Option.bind_eq_some_iff.mp chosen
      split at chosen
      · next named =>
        have chosen := guard_bind chosen
        obtain ⟨_, _, chosen⟩ := Option.bind_eq_some_iff.mp chosen
        have chosen := guard_bind chosen
        cases chosen
        exact drop_ok (p := .node p.prod p.kids.dropLast) above (plain_two named) shorter
      · cases chosen
  · cases chosen

theorem AtomOk.borrow {a w p : Tree} (ok : AtomOk prm src scope N a) (kids : a.kids = [.node "borrow_expr" [w, p]]) :
    BorrowOk prm src scope N p := by
  obtain ⟨_, place, set⟩ := ok w p kids
  unfold BorrowOk
  split
  · next run => exact run_ok run place
  · split
    · next chosen => exact ⟨entries_ok chosen place, set _ _ chosen⟩
    · split
      · next chosen => exact descriptor_ok chosen place
      · exact place

/-! ## The walk over operands -/

theorem fromResult_forms {r : Except String Owned} {k : Held → Row P} (hk : ∀ v, Forms Y R W (k (.owned v))) :
    Forms Y R W (fromResult r k) := by
  cases r with
  | ok v => exact hk v
  | error why => exact .outside why

theorem run_only {sub? : Option Subscript} {base lo hi : Held} {k : Held → Row P}
    (hb : Only M base) (hk : ∀ h : Held, Only M h → Forms Y R W (k h)) :
    Forms Y R W (withRun sub? base lo hi k) := by
  cases base with
  | owned v =>
    simp only [withRun]
    repeat' first
      | exact .outside _
      | split
  | range b es ks =>
    simp only [withRun]
    repeat' first
      | exact .outside _
      | exact hk _ (cut_only hb _ _)
      | split
  | ref q ks =>
    simp only [withRun]
    repeat' first
      | exact .outside _
      | exact hk _ (slots_only hb _ _ _ _)
      | (refine .any ?_; intro _)
      | split

theorem count_forms {k : Held → Row P} (hk : ∀ v, Forms Y R W (k (.owned v))) (h : Held) :
    Forms Y R W (withCount k h) := by
  simp only [withCount]
  split
  · exact hk _
  · exact .outside _

theorem length_forms {k : Place → List Place → Row P} (hk : ∀ q ks, Only R (.ref q ks) → Forms Y R W (k q ks))
    {h : Held} (hh : Only R h) : Forms Y R W (withEntriesLength k h) := by
  cases h with
  | owned v => exact .outside _
  | ref q ks => exact .outside _
  | range b es ks =>
    obtain ⟨m, start⟩ := b
    cases start with
    | some => exact .outside _
    | none =>
      refine hk _ _ (ref_only (RootOk.of_root (p := m) rfl (hh m (range_places.mpr (.inr (.inl rfl))))) ?_)
      exact fun p hp => hh p (range_places.mpr (.inr (.inr hp)))

theorem keyBytes_forms {ps : List Place} {k : Prelude.MapKey → Row P} (hk : ∀ key, Forms Y R W (k key)) :
    Forms Y R W (Row.readKeyBytes ps k) := by
  induction ps generalizing k with
  | nil => exact hk []
  | cons p ps ih =>
    refine .any fun h => ?_
    cases h with
    | owned v =>
      dsimp only
      cases Prelude.KeySet.byte (some v) with
      | some b => exact ih fun key => hk (b :: key)
      | none => exact .outside _
    | ref | range => exact .outside _

theorem entries_forms {p q : KeyedPlace} {k : Held → Row P} (hp : Only M p.borrowed) (hq : Only M q.borrowed)
    (hk : ∀ h : Held, Only M h → Forms Y R W (k h)) :
    Forms Y R W (Row.mapEntries p.borrowed q.borrowed k) := by
  refine .any fun h => ?_
  cases h with
  | owned v =>
    dsimp only
    cases Prelude.KeySet.ofOwned v with
    | some keys =>
      refine hk _ fun r hr => ?_
      rcases range_places.mp hr with hr | rfl | hr
      · obtain ⟨key, _, rfl⟩ := List.mem_map.mp hr
        exact RootOk.of_root (p := p.place) rfl (Only.place hp)
      · exact Only.place hp
      · rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · exact Only.keys hp r hr
          · exact Only.keys hq r hr
        · obtain rfl := List.mem_singleton.mp hr
          exact Only.place hq
    | none => exact .outside _
  | ref | range => exact .outside _

/-- The binding a place starts at is admitted where the borrow is. -/
theorem Only.based {C : Prop} {p : Tree} {h : Held}
    (only : Only (fun a n => R a n ∨ (a = act ∧ Base scope p n)) h) (ok : C → PlaceOk scope (R act) p) :
    Only (fun a n => R a n ∨ ¬ C) h :=
  under (fun q hq => (only q hq).free) fun c => only.mono fun _ n o => o.elim id fun ⟨same, base⟩ => by
    rw [same]
    exact ok c n base

private theorem skipped {s : Tree} {rest : List Tree} {C : Prop} (plain : isReferentStep s = false)
    (h : rest.any isReferentStep = true → C) : (s :: rest).any isReferentStep = true → C := by
  intro yes
  rw [List.any_cons, plain, Bool.false_or] at yes
  exact h yes

private theorem operands (prm : RowParams) (src : Source) (act : ActId) {scope : List (String × String)}
    (free : ScopeFree scope) (R : ActId → String → Prop) (fuel : Nat) :
    (∀ a (k : Held → Row P),
      (∀ h : Held, Only (fun b n => R b n ∨ ¬ AtomOk prm src scope (R act) a) h → Forms Y R W (k h)) →
      Forms Y R W (withAtom prm src act scope fuel a k)) ∧
    (∀ p (k : KeyedPlace → Row P),
      (∀ q : KeyedPlace, Only (fun b n => R b n ∨ (b = act ∧ Base scope p n)) q.borrowed →
        Forms Y R W (k q)) →
      Forms Y R W (withPlace prm src act scope fuel p k)) ∧
    (∀ (M : ActId → String → Prop), (∀ b n, R b n → M b n) →
      ∀ (p : KeyedPlace) ss (k : KeyedPlace → Row P),
      Only M p.borrowed →
      (∀ q : KeyedPlace, Only M q.borrowed → (ss.any isReferentStep = true → Only R q.borrowed) →
        Forms Y R W (k q)) →
      Forms Y R W (withSteps prm src act scope fuel p ss k)) ∧
    (∀ r (k : Held → Row P),
      (∀ h : Held, Only (fun b n => R b n ∨ ¬ RunOk scope (R act) r) h → Forms Y R W (k h)) →
      Forms Y R W (withRunOf prm src act scope fuel r k)) ∧
    (∀ (M : ActId → String → Prop), (∀ b n, R b n → M b n) →
      ∀ (h : Held) s ss (k : KeyedPlace → Row P), Only M h →
      (∀ q : KeyedPlace, Only M q.borrowed → (ss.any isReferentStep = true → Only R q.borrowed) →
        Forms Y R W (k q)) →
      Forms Y R W (withRangeStep prm src act scope fuel h s ss k)) ∧
    (∀ (M : ActId → String → Prop), (∀ b n, R b n → M b n) →
      ∀ (h : Held) ss (k : KeyedPlace → Row P), Only M h →
      (∀ q : KeyedPlace, Only M q.borrowed → (ss.any isReferentStep = true → Only R q.borrowed) →
        Forms Y R W (k q)) →
      Forms Y R W (withElement prm src act scope fuel h ss k)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;> exact .outside _
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a k hk
      have up : ∀ h : Held, Only R h → Forms Y R W (k h) := fun h hh => hk h (hh.mono fun _ _ => .inl)
      rw [withAtom]
      split
      · split
        · exact up _ (owned_only _)
        · exact .outside _
      · exact place _ _ fun q hq => .consume (Only.place hq).free up
      · rename_i w p kids
        have borrow : AtomOk prm src scope (R act) a → BorrowOk prm src scope (R act) p := fun ok => ok.borrow kids
        unfold BorrowOk at borrow
        revert borrow
        cases runBorrow? p with
        | some r =>
          intro borrow
          dsimp only at borrow ⊢
          exact runOf _ _ fun h hh => hk h (hh.mono fun _ _ o => o.imp id fun no ok => no (borrow ok))
        | none =>
          dsimp only
          cases entriesBorrow? (prm.key src) p with
          | some ends =>
            obtain ⟨m, set⟩ := ends
            intro borrow
            dsimp only at borrow ⊢
            exact place _ _ fun q hq => place _ _ fun s hs =>
              entries_forms (hq.based fun ok => (borrow ok).1) (hs.based fun ok => (borrow ok).2) hk
          | none =>
            intro borrow
            dsimp only at borrow ⊢
            split
            · split
              · exact place _ _ fun q hq => .read (Only.place hq).free fun h hh =>
                  length_forms (fun _ _ only => up _ only) hh
              · exact .outside _
            · revert borrow
              cases descriptorBorrow? (prm.storage src) p with
              | some d =>
                intro borrow
                dsimp only at borrow ⊢
                refine place _ _ fun q hq => ?_
                have from_ := hq.based borrow
                have next (i : Held) : Forms Y R W (withDescriptor d q i k) := by
                  unfold withDescriptor
                  repeat' first
                    | exact .outside _
                    | exact run_only from_ hk
                    | (refine .any ?_; intro _)
                    | split
                split
                · exact atom _ _ fun i _ => next i
                · exact next _
              | none =>
                intro borrow
                dsimp only at borrow ⊢
                exact place _ _ fun q hq => hk _ (hq.based borrow)
      · repeat' first
          | exact .outside _
          | exact place _ _ fun _ hq => .read (Only.place hq).free up
          | exact place _ _ fun _ _ => .any fun h => count_forms (fun _ => up _ (owned_only _)) h
          | exact place _ _ fun _ hq => .read (Only.place hq).free fun _ hh =>
              length_forms (fun _ _ only => .read (Only.place only).free up) hh
          | exact place _ _ fun _ _ => up _ (owned_only _)
          | exact runOf _ _ fun h _ => count_forms (fun _ => up _ (owned_only _)) h
          | split
      · exact .outside _
    · intro p k hk
      rw [withPlace]
      split
      · rename_i x ss kids
        split
        · rename_i r look
          refine steps (fun b n => R b n ∨ (b = act ∧ n = r)) (fun _ _ => .inl) _ _ _ ?_ fun q hq more => hk q ?_
          · exact ref_only (fun b n is => by cases is; exact ⟨(free _ _ look).readable, .inr ⟨rfl, rfl⟩⟩)
              fun _ no => nomatch no
          · cases step : ss.any isReferentStep with
            | true => exact (more step).mono fun _ _ => .inl
            | false =>
              exact hq.mono fun _ _ o => o.imp id fun e => ⟨e.1, x, ss, kids, step, by rw [e.2]; exact look⟩
        · exact .outside _
      · exact .outside _
    · intro M sub p ss k hp hk
      cases ss with
      | nil =>
        rw [withSteps]
        exact hk p hp fun no => absurd no (by decide)
      | cons s rest =>
        simp only [withSteps, withSlot]
        repeat' first
          | exact .outside _
          | exact steps M sub _ _ _ (keyed (p := p) rfl hp)
              fun q hq more => hk q hq (skipped (plain_two (by assumption)) more)
          | exact steps R (fun _ _ => id) _ _ _ (deref_keyed (by assumption) (by assumption))
              fun q hq _ => hk q (hq.mono sub) fun _ => hq
          | exact range R (fun _ _ => id) _ _ _ _ (by assumption) fun q hq _ => hk q (hq.mono sub) fun _ => hq
          | exact element R (fun _ _ => id) _ _ _ (by assumption) fun q hq _ => hk q (hq.mono sub) fun _ => hq
          | exact range M sub _ _ _ _ hp fun q hq more => hk q hq (skipped (plain_two (by assumption)) more)
          | (refine .read (RootFree.of_root (p := p.place) rfl (Only.place hp).free) ?_; intro h hh)
          | (refine keyBytes_forms ?_; intro _)
          | (refine atom _ _ ?_; intro _ _)
          | split
    · intro r k hk
      rw [withRunOf]
      refine place _ _ fun q hq => ?_
      have go : ∀ base : Held, Only (fun b n => R b n ∨ ¬ RunOk scope (R act) r) base →
          Forms Y R W (withAtom prm src act scope fuel r.lo fun lo => withAtom prm src act scope fuel r.hi fun hi =>
            withRun (prm.subscript src r.step) base lo hi k) :=
        fun base hb => atom _ _ fun _ _ => atom _ _ fun _ _ => run_only hb hk
      unfold withRunBase
      split
      · exact .read (Only.place hq).free fun h hh => go h (hh.mono fun _ _ => .inl)
      · rename_i no
        have bare : r.holder = none := by simpa using no
        rw [bare] at hq
        exact go _ (Only.based (p := r.base) hq fun ok => ok bare)
    · intro M sub h s ss k hh hk
      rw [withRangeStep]
      split
      · exact atom _ _ fun _ _ => atom _ _ fun _ _ => run_only hh fun _ hr => element M sub _ _ _ hr hk
      · exact .outside _
    · intro M sub h ss k hh hk
      cases ss with
      | nil =>
        rw [withElement]
        exact .outside _
      | cons s rest =>
        rw [withElement]
        repeat' first
          | exact .outside _
          | exact steps M sub _ _ _ (deref_keyed (by assumption) hh)
              fun q hq more => hk q hq (skipped (plain_two (by assumption)) more)
          | (refine atom _ _ ?_; intro _ _)
          | split

/-! ## Operands, arguments and expressions -/

def ArgsOnly (R : ActId → String → Prop) (args : List (String × Held)) : Prop := ∀ a ∈ args, Only R a.2

/-- No argument has an opened state's name. -/
def ArgsNamed (args : List (String × Held)) : Prop := ∀ a ∈ args, namesOpened a.1 = false

private theorem args_of {A : Tree → Prop} {e : Tree} {l : List Tree} (ok : KnownReferents.Args A e)
    (kids : e.kids = l) :
    KnownReferents.Args A (.node "expr" l) := by
  unfold KnownReferents.Args operandsOf at ok ⊢
  rw [kids] at ok
  exact ok

private theorem infix_args {A : Tree → Prop} {e a op b : Tree} (kids : e.kids = [a, .node "infix_tail" [op, b]])
    (ok : KnownReferents.Args A e) : ∀ t ∈ [a, b], A t := args_of ok kids

private theorem atom_args {A : Tree → Prop} {e : Tree} {ak : List Tree} (kids : e.kids = [.node "atom" ak])
    (ok : KnownReferents.Args A e) : A (.node "atom" ak) :=
  (show ∀ t ∈ [Tree.node "atom" ak], A t from args_of ok kids) _ List.mem_cons_self

private theorem truth_args {A : Tree → Prop} {e row : Tree} {rest : List Tree}
    (kids : e.kids = [.node "truth_apply" (row :: rest)]) (ok : KnownReferents.Args A e) :
    ∀ t ∈ rest.filter (·.prod == "atom"), A t := args_of ok kids

private theorem call_atoms {A : Tree → Prop} {e : Tree} {ck : List Tree} (kids : e.kids = [.node "call" ck])
    (ok : KnownReferents.Args A e) : ∀ t ∈ (callArgs ck).map (·.2), A t := KnownReferents.args_call ok kids

theorem no_values : ∀ v ∈ ([] : List Held), Only R v := fun _ no => nomatch no

theorem cons_values {h : Held} {vs : List Held} (one : Only R h) (more : ∀ v ∈ vs, Only R v) :
    ∀ v ∈ h :: vs, Only R v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact one
  · exact more v hv

theorem exchange_forms (reached : ∀ p, RootOk R p → W p) {a b : Place} {ka kb : List Place} {next : Row P}
    (both : ∀ v ∈ [Held.ref a ka, Held.ref b kb], Only R v) (hn : Forms Y R W next) :
    Forms Y R W (Row.exchange a b next) := by
  unfold Row.exchange
  have one := Only.place (both _ List.mem_cons_self)
  have two := Only.place (both _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact .read one.free fun _ hx => .read two.free fun _ hy =>
    .write one.free.unopened (reached _ one) hy (.write two.free.unopened (reached _ two) hx hn)

variable {fuel : Nat} (free : ScopeFree scope)
include free

theorem atom_forms {a : Tree} {k : Held → Row P} (ok : AtomOk prm src scope (R act) a)
    (hk : ∀ h : Held, Only R h → Forms Y R W (k h)) : Forms Y R W (withAtom prm src act scope fuel a k) :=
  (operands prm src act free R fuel).1 a k fun h hh => hk h (hh.meets ok)

/-- An atom whose value goes nowhere as a reference. -/
theorem atom_any {a : Tree} {k : Held → Row P} (hk : ∀ h : Held, Forms Y R W (k h)) :
    Forms Y R W (withAtom prm src act scope fuel a k) :=
  (operands prm src act free R fuel).1 a k fun h _ => hk h

theorem place_forms {p : Tree} {k : KeyedPlace → Row P} (ok : PlaceOk scope (R act) p)
    (hk : ∀ q : KeyedPlace, Only R q.borrowed → Forms Y R W (k q)) :
    Forms Y R W (withPlace prm src act scope fuel p k) :=
  (operands prm src act free R fuel).2.1 p k fun q hq => hk q (hq.mono fun _ n o => o.elim id fun ⟨same, base⟩ => by
    rw [same]
    exact ok n base)

/-- A place that is read, taken or written, and not borrowed. -/
theorem place_any {p : Tree} {k : KeyedPlace → Row P}
    (hk : ∀ q : KeyedPlace, RootFree q.place → Forms Y R W (k q)) :
    Forms Y R W (withPlace prm src act scope fuel p k) :=
  (operands prm src act free R fuel).2.1 p k fun q hq => hk q (Only.place hq).free

/-- A place that is written: what is known of the binding it starts at, and that
it lies below it where its steps lead there. -/
theorem place_set {p : Tree} {k : KeyedPlace → Row P}
    (hk : ∀ q : KeyedPlace, Only (fun b n => R b n ∨ (b = act ∧ Base scope p n)) q.borrowed →
      PlacePaths.Below p q.place → Forms Y R W (k q)) :
    Forms Y R W (withPlace prm src act scope fuel p k) := by
  classical
  let l : KeyedPlace → Row P := fun q => if PlacePaths.Below p q.place then k q else .outside ""
  rw [PlacePaths.place_congr (l := l) fun q hq => (ite_eq_left hq).symm]
  refine (operands prm src act free R fuel).2.1 p l fun q hq => ?_
  by_cases below : PlacePaths.Below p q.place
  · rw [show l q = k q from ite_eq_left below]
    exact hk q hq below
  · rw [show l q = .outside "" from ite_eq_right below]
    exact .outside _

theorem handles_forms {ps : List Tree} {k : List ObjId → Row P} (hk : ∀ os, Forms Y R W (k os)) :
    Forms Y R W (withHandles prm src act scope fuel ps k) := by
  induction ps generalizing k with
  | nil =>
    rw [withHandles]
    exact hk []
  | cons p ps ih =>
    rw [withHandles]
    refine place_any free fun q _ => .any fun h => ?_
    split
    · exact ih fun os => hk (_ :: os)
    · exact .outside _

theorem atoms_forms {ns : List Tree} {k : List Held → Row P} (ok : ∀ a ∈ ns, AtomOk prm src scope (R act) a)
    (hk : ∀ vs : List Held, (∀ v ∈ vs, Only R v) → Forms Y R W (k vs)) :
    Forms Y R W (withAtoms prm src act scope fuel ns k) := by
  induction ns generalizing k with
  | nil =>
    rw [withAtoms]
    exact hk [] no_values
  | cons n ns ih =>
    rw [withAtoms]
    exact atom_forms free (ok n List.mem_cons_self) fun v hv =>
      ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) fun vs hvs => hk (v :: vs) (cons_values hv hvs)

theorem args_forms {as : List (String × Tree)} {k : List (String × Held) → Row P}
    (ok : KnownReferents.Arguments (AtomOk prm src scope (R act)) as) (names : ∀ a ∈ as, namesOpened a.1 = false)
    (hk : ∀ args, ArgsOnly R args → ArgsNamed args → Forms Y R W (k args)) :
    Forms Y R W (withArgs prm src act scope fuel as k) := by
  unfold withArgs
  refine atoms_forms free (fun a ha => ?_) fun vs hvs => hk _ (fun a ha => hvs _ (List.of_mem_zip ha).2) fun a ha => by
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp (List.of_mem_zip ha).1
    rw [← eq]
    exact names x hx
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact ok x hx

theorem expr_forms (reached : ∀ p, RootOk R p → W p) {e : Tree} {k : Held → Row P}
    (ok : KnownReferents.Args (AtomOk prm src scope (R act)) e)
    (hk : ∀ h : Held, Only R h → Forms Y R W (k h)) : Forms Y R W (withExpr prm src act scope fuel e k) := by
  simp only [withExpr]
  repeat' first
    | exact .outside _
    | exact hk _ (owned_only _)
    | exact atom_forms free (atom_args (by assumption) ok) hk
    | exact fromResult_forms fun _ => hk _ (owned_only _)
    | exact exchange_forms reached (by assumption) (hk _ (owned_only _))
    | (refine atoms_forms free (infix_args (by assumption) ok) ?_; intro _ _)
    | (refine atoms_forms free (truth_args (by assumption) ok) ?_; intro _ _)
    | (refine atoms_forms free (call_atoms (by assumption) ok) ?_; intro _ _)
    | split

theorem exprs_forms (reached : ∀ p, RootOk R p → W p) {es : List Tree} {k : List Held → Row P}
    (ok : ∀ e ∈ es, KnownReferents.Args (AtomOk prm src scope (R act)) e)
    (hk : ∀ vs : List Held, (∀ v ∈ vs, Only R v) → Forms Y R W (k vs)) :
    Forms Y R W (withExprs prm src act scope fuel es k) := by
  induction es generalizing k with
  | nil =>
    rw [withExprs]
    exact hk [] no_values
  | cons e es ih =>
    rw [withExprs]
    exact expr_forms free reached (ok e List.mem_cons_self) fun h hh =>
      ih (fun e he => ok e (List.mem_cons_of_mem _ he)) fun vs hvs => hk (h :: vs) (cons_values hh hvs)

#print axioms Forms.run
#print axioms expr_forms

end Kernel.DescribeProof.RowTargets
