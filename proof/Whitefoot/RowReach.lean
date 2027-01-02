module

public import Whitefoot.SourceCopies
public import Whitefoot.SyntaxProof.DeliveryWalk

/-!
# The places a source's row names lead from the names in its scope

A row of the construct table names bindings its statement writes or has in
scope, places under those, and places the values it reads select. `RowReach`
says so for any set `T` of places that is closed under going further down a
place (`Names.under`): the row's accesses are at places of `T`, and so are the
places of the values it writes and passes on, as long as each value it reads
names places of `T` alone. It also records where a row's handles come from: a
share, and each object an atomic statement holds, is of a handle that the row
read before it wrote anything (`Got`).

`sourceRow_reach` proves it of each row at a point of a source from the names
in scope at that point (`PointNames`). A row of a member runs with some of
those names moved to other activations, which `T` accounts for. A call that is
a member has private references only to the bindings its operands are written
with, so the walk over operands asks only about those (`Starts`).
-/

@[expose] public section


namespace Kernel.RowReaches

variable {P : Type}

/-- Every place a value names is of `T`. -/
def Within (T : Place → Prop) (h : Held) : Prop := ∀ p ∈ h.places, T p

/-- A guard's test that reads at places of `T`, whatever values with places of
`T` it reads. -/
inductive TestReach (T : Place → Prop) : Test → Prop where
  | read {p : Place} {k : Held → Test} : T p → (∀ h : Held, Within T h → TestReach T (k h)) → TestReach T (.read p k)
  | result (b : Bool) : TestReach T (.result b)
  | outside (why : String) : TestReach T (.outside why)

/-- The guard a control begins reads at places of `T`. -/
def Tests (T : Place → Prop) : Control P → Prop
  | .atomicBegin _ h _ => ∀ vs, TestReach T (h.test vs)
  | _ => True

/-- The handles a control uses are those of `Got`. -/
def Picks (Got : ObjId → Prop) : Control P → Prop
  | .share o _ _ => Got o
  | .atomicBegin o h _ => ∀ i ∈ h.held o, Got i
  | _ => True

/-- What a control names and passes on lies in `T`, it leaves no word for a
guard, the handles it uses are of `Got`, and its guard reads in `T`. -/
structure ControlReach (T : Place → Prop) (Got : ObjId → Prop) (c : Control P) : Prop where
  places : ∀ p ∈ c.places, T p
  passes : ∀ v ∈ c.passes, Within T v
  words : c.guardWords = []
  picks : Picks Got c
  tests : Tests T c

/-- A row whose accesses are at places of `T` whatever values with places of
`T` it reads. The index tells whether the row has written nothing yet: a handle
that it reads then is of `Got`. -/
inductive RowReach (T : Place → Prop) (Got : ObjId → Prop) : Bool → Row P → Prop where
  | read {fresh : Bool} {p : Place} {k : Held → Row P} : T p →
      (∀ h : Held, Within T h → (fresh = true → ∀ o, h = .owned (.handle o) → Got o) → RowReach T Got fresh (k h)) →
      RowReach T Got fresh (.read p k)
  | consume {fresh mark : Bool} {p : Place} {k : Held → Row P} : T p →
      (∀ h : Held, Within T h → RowReach T Got fresh (k h)) → RowReach T Got fresh (.consume p k mark)
  | write {fresh : Bool} {p : Place} {v : Held} {n : Row P} : T p → Within T v → RowReach T Got false n →
      RowReach T Got fresh (.write p v n)
  | outside {fresh : Bool} (why : String) : RowReach T Got fresh (.outside why)
  | finish {fresh : Bool} {c : Control P} : ControlReach T Got c → RowReach T Got fresh (.finish c)

/-- The places the operands of a row of activation `act` may start from: a
binding under each name of `N`, a named constant, and the value of a frozen
object, where a field step goes on from the handle it reads. The set goes on
below each place. -/
structure Bindings (T : Place → Prop) (act : ActId) (N : String → Prop) : Prop where
  under : ∀ {p : Place} (s : Path), T p → T ⟨p.root, p.path ++ s⟩
  own : ∀ {x : String}, N x → T (Place.binding act x)
  constant : ∀ x, T ⟨.constant x, []⟩
  frozen : ∀ o, T ⟨.frozen o, []⟩

/-- The places a row of activation `act` may start from: those of its operands,
the state of an object, and the bindings the construct table makes for itself. -/
structure Names (T : Place → Prop) (act : ActId) (N : String → Prop) : Prop extends Bindings T act N where
  state : ∀ o, T ⟨.state o, []⟩
  hidden : ∀ (x : String) (pos : SPos), N (hiddenName x pos)
  slot : ∀ i : Nat, N s!"#list{i}"
  displaced : N displacedName

/-- The names in scope at a position of a function, those its statement binds
under a name of the source, and, for a `give`, the one its value is delivered
to. -/
structure PointNames (N : String → Prop) (f : SourceFn) (pos : SPos) : Prop where
  scope : ∀ pi, posInfo f pos = some pi → ScopeOf N pi.scope
  point : ∀ phase, NamesOf N (pointScopeBy posInfo f pos phase)
  here : ∀ x, SourceNames.HoldName x → N (binderName x pos)
  block : ∀ x k, OpenName x → N (binderName x (pos ++ [k]))
  init : ∀ pi, posInfo f pos = some pi → pi.stmt.prod = "give_stmt" → ∀ q x,
    enclosingInit f.body pos = some (q, x) → N (binderName x q)

/-- The releases a reader gives are of the bindings it was asked for. -/
structure ReleasesNamed (prm : RowParams) : Prop where
  release : ∀ pt act gone, ∀ e ∈ prm.release pt act gone, ∃ x ∈ gone, ∃ path, e.1 = ⟨.binding act x, path⟩
  remaining : ∀ pt act gone rest, prm.remaining pt act gone = some rest →
    ∀ e ∈ rest, ∃ x ∈ gone, ∃ path, e.1 = ⟨.binding act x, path⟩

/-! ## Values -/

section Values

variable {T : Place → Prop}

theorem owned_within (v : Owned) : Within T (.owned v) := by
  intro p hp
  rw [FrameReach.owned_places] at hp
  cases hp

theorem ref_within {q : Place} {ks : List Place} (h : T q) (hks : ∀ p ∈ ks, T p) : Within T (.ref q ks) := by
  intro p hp
  rcases ref_places.mp hp with rfl | hp
  · exact h
  · exact hks p hp

theorem ref_target {q : Place} {ks : List Place} (h : Within T (.ref q ks)) : T q := h q (ref_places.mpr (.inl rfl))

theorem keys_within {h : Held} (w : Within T h) : ∀ p ∈ h.selectors, T p := by
  intro p hp
  cases h with
  | owned v => cases hp
  | ref q ks => exact w p (ref_places.mpr (.inr hp))
  | range b es ks => exact w p (range_places.mpr (.inr (.inr hp)))

theorem cut_within {b : RunBase} {es ks : List Place} (h : Within T (.range b es ks)) (i j : Nat) :
    Within T (.range b ((es.drop i).take j) ks) := by
  intro p hp
  rcases range_places.mp hp with hp | hp
  · exact h p (range_places.mpr (.inl (List.mem_of_mem_drop (List.mem_of_mem_take hp))))
  · exact h p (range_places.mpr (.inr hp))

theorem deref_within {h : Held} {sel : DerefSel} {q : Place} (e : derefStep h sel = some (.inl q))
    (w : Within T h) : T q := by
  unfold derefStep at e
  split at e
  · cases e
    exact ref_target w
  · obtain ⟨p, at_, eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    exact w _ (range_places.mpr (.inl (List.mem_of_getElem? at_)))
  · cases e
  · cases e

private theorem noValues : ∀ v ∈ ([] : List Held), Within T v := fun _ mem => by cases mem

private theorem consValues {h : Held} {vs : List Held} (one : Within T h) (more : ∀ v ∈ vs, Within T v) :
    ∀ v ∈ h :: vs, Within T v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact one
  · exact more v hv

/-- Arguments whose values name places of `T`. -/
def ArgsWithin (T : Place → Prop) (args : List (String × Held)) : Prop := ∀ a ∈ args, Within T a.2

private theorem argValues {args : List (String × Held)} (h : ArgsWithin T args) :
    ∀ v ∈ args.map (·.2), Within T v := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  exact h a ha

end Values

variable {T : Place → Prop} {Got : ObjId → Prop} {N : String → Prop} {act : ActId}

/-! ## Controls -/

section Controls

variable {fresh : Bool}

private theorem finishCall {e r : P} {args : List (String × Held)} {dests : List Place} (h : ArgsWithin T args)
    (hd : ∀ p ∈ dests, T p) : RowReach T Got fresh (.finish (.call e args dests r)) :=
  .finish ⟨hd, argValues h, rfl, trivial, trivial⟩

private theorem finishStart {e r : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} (h : ArgsWithin T args) (hd : ∀ p, dest = some p → T p) :
    RowReach T Got fresh (.finish (.start e args dest r walk)) :=
  .finish ⟨fun p hp => hd p (Option.mem_toList.mp hp), argValues h, rfl, trivial, trivial⟩

private theorem noDest : ∀ p, (none : Option Place) = some p → T p := fun _ no => by cases no

private theorem someDest {q : Place} (h : T q) : ∀ p, some q = some p → T p := fun _ e => by
  cases e
  exact h

private theorem finishExit {ends : List String} {rel : List (Place × (Owned → List ObjId))} {next : P}
    (hr : ∀ e ∈ rel, T e.1) : RowReach T Got fresh (.finish (.scopeExit ends rel next)) := by
  refine .finish ⟨fun p hp => ?_, noValues, rfl, trivial, trivial⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact hr e he

private theorem oneDest {q : Place} (h : T q) : ∀ p ∈ [q], T p := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact h

private theorem finishCreate {kind : ObjKind} {walk : Owned → List ObjId} {v : Owned} {dest : Place} {next : P}
    (h : T dest) : RowReach T Got fresh (.finish (.create kind walk v dest next)) :=
  .finish ⟨oneDest h, noValues, rfl, trivial, trivial⟩

private theorem finishShare {o : ObjId} {dest : Place} {next : P} (h : T dest) (got : Got o) :
    RowReach T Got fresh (.finish (.share o dest next)) :=
  .finish ⟨oneDest h, noValues, rfl, got, trivial⟩

private theorem finishJoinOne {dest : Place} {next : P} (h : T dest) :
    RowReach T Got fresh (.finish (.joinOne dest next)) :=
  .finish ⟨oneDest h, noValues, rfl, trivial, trivial⟩

theorem finishRet {vs : List Owned} : RowReach (P := P) T Got fresh (.finish (.ret vs)) := by
  refine .finish ⟨fun _ no => (by cases no), fun v hv => ?_, rfl, trivial, trivial⟩
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
  exact owned_within w

private theorem fresh_mem {o : ObjId} : ∀ {os seen : List ObjId}, o ∈ freshObjects seen os → o ∈ os
  | [], _, h => by cases h
  | x :: xs, seen, h => by
    simp only [freshObjects] at h
    split at h
    · exact List.mem_cons_of_mem _ (fresh_mem h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (fresh_mem h)

private theorem finishBegin {os : List ObjId} {k : Nat} {o : ObjId} {h : Atomic} {next : P} (got : ∀ i ∈ os, Got i)
    (at_ : os[k]? = some o) (words : h.words = []) (beside : h.beside = os.eraseIdx k)
    (tests : ∀ vs, TestReach T (h.test vs)) :
    RowReach T Got fresh (.finish (.atomicBegin o h next)) := by
  refine .finish ⟨fun _ no => (by cases no), noValues, words, fun i hi => ?_, tests⟩
  rcases List.mem_cons.mp hi with rfl | hi
  · exact got _ (List.mem_of_getElem? at_)
  · have mem := fresh_mem hi
    rw [beside] at mem
    exact got i (List.mem_of_mem_eraseIdx mem)

private theorem finishTail {e : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (h : ArgsWithin T args) (hr : ∀ e ∈ rel, T e.1) : RowReach T Got fresh (.finish (.tail e args rel)) := by
  refine .finish ⟨fun p hp => ?_, argValues h, rfl, trivial, trivial⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact hr e he

private theorem finishHost {fn : HostFn} {vs : List Owned} {waits : Bool} {dest : Place} {writes : List Place}
    {next : P} (hd : T dest) (hw : ∀ p ∈ writes, T p) :
    RowReach T Got fresh (.finish (.host fn vs waits dest writes next)) := by
  refine .finish ⟨fun p hp => ?_, noValues, rfl, trivial, trivial⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hd
  · exact hw p hp

theorem finishQuiet {c : Control P} (places : c.places = []) (passes : c.passes = [])
    (words : c.guardWords = []) (picks : Picks Got c) (tests : Tests T c) : RowReach T Got fresh (.finish c) :=
  .finish ⟨by rw [places]; exact fun _ no => (by cases no), by rw [passes]; exact noValues, words, picks, tests⟩

private theorem finishing {c : Control P} (h : RowReach T Got fresh (.finish c)) : RowReach T Got fresh (.finish c) := h

private theorem reach_ite {c : Prop} [Decidable c] {a b : Row P} (yes : RowReach T Got fresh a)
    (no : RowReach T Got fresh b) : RowReach T Got fresh (if c then a else b) := by
  split
  · exact yes
  · exact no

end Controls

/-! ## Evaluating operands -/

/-- A property of rows that a walk over operands keeps, as
`SourceCopies.WalkClosed`, with the places of `T`. -/
structure WalkReach (T : Place → Prop) (G : Row P → Prop) : Prop where
  outside : ∀ why, G (.outside why)
  read : ∀ {p : Place} {k : Held → Row P}, T p → (∀ h : Held, Within T h → G (k h)) → G (.read p k)
  consume : ∀ {p : Place} {mark : Bool} {k : Held → Row P}, T p → (∀ h : Held, Within T h → G (k h)) →
    G (.consume p k mark)

theorem reach_closed {fresh : Bool} : WalkReach T (RowReach (P := P) T Got fresh) :=
  ⟨.outside, fun at_ rest => .read at_ fun h hh _ => rest h hh, .consume⟩

section Operands

variable {G : Row P → Prop}

private theorem reach_runBase (cl : WalkReach T G) {held : Bool} {p : KeyedPlace} {k : Held → Row P}
    (hp : Within T p.borrowed) (hk : ∀ h : Held, Within T h → G (k h)) : G (withRunBase held p k) := by
  cases held with
  | true => exact cl.read (ref_target hp) hk
  | false => exact hk _ hp

private theorem slots_within (S : Bindings T act N) {q : Place} {ks : List Place} (h : Within T (.ref q ks))
    (sub : Subscript) (hd cap : Nat) (offs : List Nat) :
    Within T (.range q.run (slotPlaces sub q hd cap offs) ks) := by
  intro p hp
  rcases range_places.mp hp with hp | rfl | hp
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    exact S.under (p := q) _ (ref_target h)
  · exact ref_target h
  · exact keys_within h p hp

private theorem reach_run (cl : WalkReach T G) (S : Bindings T act N) {sub? : Option Subscript} {base lo hi : Held}
    {k : Held → Row P} (hb : Within T base) (hk : ∀ h : Held, Within T h → G (k h)) :
    G (withRun sub? base lo hi k) := by
  cases base with
  | owned v =>
    simp only [withRun]
    repeat' first
      | exact cl.outside _
      | split
  | range b es ks =>
    simp only [withRun]
    repeat' first
      | exact cl.outside _
      | exact hk _ (cut_within hb _ _)
      | split
  | ref q ks =>
    have hq := ref_target hb
    simp only [withRun]
    repeat' first
      | exact cl.outside _
      | exact hk _ (slots_within S hb _ _ _ _)
      | (refine cl.read (S.under (p := q) _ hq) ?_; intro _ _)
      | split

private theorem reach_count (cl : WalkReach T G) {k : Held → Row P} (hk : ∀ h : Held, Within T h → G (k h))
    (h : Held) : G (withCount k h) := by
  simp only [withCount]
  split
  · exact hk _ (owned_within _)
  · exact cl.outside _

private theorem reach_entries (cl : WalkReach T G) (S : Bindings T act N) {k : Place → List Place → Row P}
    (hk : ∀ q ks, T q → (∀ p ∈ ks, T p) → G (k q ks)) {h : Held} (hh : Within T h) :
    G (withEntriesLength k h) := by
  cases h with
  | owned v => exact cl.outside _
  | ref q ks => exact cl.outside _
  | range b es ks =>
    obtain ⟨m, keyed⟩ := b
    cases keyed with
    | some _ => exact cl.outside _
    | none =>
      exact hk _ _ (S.under (p := m) _ (hh m (range_places.mpr (.inr (.inl rfl)))))
        fun p hp => hh p (range_places.mpr (.inr (.inr hp)))

private theorem reach_keyBytes (cl : WalkReach T G) {ps : List Place} {k : Prelude.MapKey → Row P}
    (hp : ∀ p ∈ ps, T p) (hk : ∀ key, G (k key)) : G (Row.readKeyBytes ps k) := by
  induction ps generalizing k with
  | nil => exact hk []
  | cons p ps ih =>
    refine cl.read (hp p List.mem_cons_self) fun h _ => ?_
    cases h with
    | owned v =>
      dsimp only
      cases Prelude.KeySet.byte (some v) with
      | some b => exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) fun key => hk (b :: key)
      | none => exact cl.outside _
    | ref | range => exact cl.outside _

private theorem reach_mapEntries (cl : WalkReach T G) (S : Bindings T act N) {p q : KeyedPlace} {k : Held → Row P}
    (hp : Within T p.borrowed) (hq : Within T q.borrowed) (hk : ∀ h : Held, Within T h → G (k h)) :
    G (Row.mapEntries p.borrowed q.borrowed k) := by
  refine cl.read (ref_target hq) fun h _ => ?_
  cases h with
  | owned v =>
    dsimp only
    cases Prelude.KeySet.ofOwned v with
    | some keys =>
      refine hk _ fun r hr => ?_
      rcases range_places.mp hr with hr | rfl | hr
      · obtain ⟨key, _, rfl⟩ := List.mem_map.mp hr
        exact S.under (p := p.place) _ (ref_target hp)
      · exact ref_target hp
      · rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · exact keys_within hp r hr
          · exact keys_within hq r hr
        · obtain rfl := List.mem_singleton.mp hr
          exact ref_target hq
    | none => exact cl.outside _
  | ref | range => exact cl.outside _

/-! ### The bindings an operand starts at -/

/-- Each place written below the children of a tree starts at a binding whose
name is of `N`, where the scope gives it one. Where the children read a held
offset, so is each held offset in scope. -/
def Starts (N : String → Prop) (scope : List (String × String)) (n : Tree) : Prop :=
  ∀ k ∈ n.kids,
    (∀ x, DeliveryProof.Desc (.node "pbase" [.leaf x]) k → ∀ b, List.lookup x.text scope = some b → N b) ∧
    (∀ w, DeliveryProof.Desc (.leaf w) k → w.text = slotWord → ∀ x b, List.lookup (slotKey x) scope = some b → N b)

section Starting

variable {scope : List (String × String)} {n p : Tree}

theorem Starts.of (hs : ScopeOf N scope) : Starts N scope n :=
  fun _ _ => ⟨fun _ _ _ found => hs.lookup found, fun _ _ _ _ _ found => hs.lookup found⟩

/-- The name of a held offset that an atom reads is of `N`. -/
theorem Starts.saved (h : Starts N scope n) {w : Tok} {p : Tree} (kids : n.kids = [.leaf w, p]) {x b : String}
    (saved : savedOffset? w p = some x) (found : List.lookup x scope = some b) : N b := by
  obtain ⟨word, _, _, _, rfl⟩ := savedOffset_shape saved
  exact (h (.leaf w) (by rw [kids]; exact List.mem_cons_self)).2 w (.refl _) word _ b found

theorem Starts.kid (h : Starts N scope n) {k : Tree} (hk : k ∈ n.kids) : Starts N scope k := by
  intro j hj
  cases k with
  | leaf _ => cases hj
  | node _ _ =>
    exact ⟨fun x below => (h _ hk).1 x (.kid hj below), fun w below => (h _ hk).2 w (.kid hj below)⟩

theorem Starts.subset (h : Starts N scope n) {name : String} {ks : List Tree} (sub : ∀ k ∈ ks, k ∈ n.kids) :
    Starts N scope (.node name ks) := fun k hk => h k (sub k hk)

theorem Starts.shorter (h : Starts N scope n) {name : String} : Starts N scope (.node name n.kids.dropLast) :=
  h.subset fun _ hk => (List.dropLast_sublist _).subset hk

theorem Starts.run (h : Starts N scope p) {r : RunBorrow} (e : runBorrow? p = some r) :
    Starts N scope (r.holder.getD r.base) ∧ Starts N scope r.lo ∧ Starts N scope r.hi := by
  unfold runBorrow? at e
  obtain ⟨last, at_, e⟩ := Option.bind_eq_some_iff.mp e
  have step := h.kid (List.mem_of_getLast? at_)
  split at e
  · next lo rest kids =>
    obtain ⟨tail, found, e⟩ := Option.bind_eq_some_iff.mp e
    have inner : Starts N scope tail :=
      step.kid (by rw [kids]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some found)))
    have low : Starts N scope lo := step.kid (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    split at e
    · cases e
      refine ⟨?_, low, by
        first
          | exact inner.kid (List.mem_cons_of_mem _ List.mem_cons_self)
          | exact inner.kid (by simp_all)⟩
      dsimp only
      split
      · exact (h.shorter (name := p.prod)).shorter
      · exact h.shorter
    · cases e
  · cases e

theorem Starts.entries (h : Starts N scope p) {key : Tree → Option KeyOffset} {m set : Tree}
    (e : entriesBorrow? key p = some (m, set)) : Starts N scope m ∧ Starts N scope set := by
  unfold entriesBorrow? at e
  obtain ⟨⟨m', s, q⟩, placed, e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  split at e
  · cases e
    unfold placedLast? at placed
    split at placed
    · next last at_ =>
      have step := h.kid (List.mem_of_getLast? at_)
      split at placed
      · next kids =>
        cases placed
        exact ⟨h.shorter, (step.kid (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self)).kid
          List.mem_cons_self⟩
      · cases placed
    · cases placed
  · cases e

theorem Starts.measured (h : Starts N scope p) {prm : RowParams} {src : Source} {b : Tree} {r : MeasureRead}
    (e : measured? prm src p = some (b, r)) : Starts N scope b := by
  unfold measured? at e
  obtain ⟨⟨b', s⟩, named, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp e
  cases e
  unfold namedLast? at named
  split at named
  · split at named
    · cases named
      exact h.shorter
    · cases named
  · cases named

theorem Starts.holder (h : Starts N scope p) {q : Tree} (e : referentHolder? p = some q) : Starts N scope q := by
  unfold referentHolder? at e
  split at e
  · cases e
    exact h.shorter
  · cases e

private theorem guard_bind {A : Type} {c : Prop} [Decidable c] {k : Unit → Option A} {x : A}
    (h : (guard c : Option Unit).bind k = some x) : k () = some x := by
  by_cases yes : c
  · simpa [guard, yes] using h
  · have h : (guard c : Option Unit).bind k = some x := h
    rw [guard, ite_eq_right yes] at h
    cases h

theorem Starts.descriptor (h : Starts N scope p) {cells : Tree → Option SelectorCells} {d : DescriptorBorrow}
    (e : descriptorBorrow? cells p = some d) :
    Starts N scope d.base ∧ ∀ a, d.index = some a → Starts N scope a := by
  unfold descriptorBorrow? at e
  obtain ⟨last, at_, e⟩ := Option.bind_eq_some_iff.mp e
  have step := h.kid (List.mem_of_getLast? at_)
  dsimp only at e
  split at e
  · have e := guard_bind e
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp e
    have e := guard_bind e
    cases e
    exact ⟨h.shorter, fun _ no => by cases no⟩
  · next l a r kids =>
    have e := guard_bind e
    have index : Starts N scope (.node "atom" a) :=
      step.kid (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    split at e
    · cases e
      exact ⟨h.shorter, fun a is => by cases is; exact index⟩
    · obtain ⟨pages, above, e⟩ := Option.bind_eq_some_iff.mp e
      split at e
      · have e := guard_bind e
        obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp e
        have e := guard_bind e
        cases e
        exact ⟨(h.shorter (name := p.prod)).shorter, fun a is => by cases is; exact index⟩
      · cases e
  · cases e

theorem Starts.ends (h : Starts N scope p) {a b : Tree} (e : rangeEnds? p = some (a, b)) :
    Starts N scope a ∧ Starts N scope b := by
  unfold rangeEnds? at e
  split at e
  · next t lo rest kids =>
    split at e
    · next found =>
      cases e
      have mem : _ ∈ Tree.leaf t :: a :: rest :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some found))
      rw [← kids] at mem
      have inner := h.kid mem
      exact ⟨h.kid (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self),
        inner.kid (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · cases e
  · cases e

end Starting

/-- The places below each tree of a list start at names of `N`. -/
abbrev AllStart (N : String → Prop) (scope : List (String × String)) (ns : List Tree) : Prop :=
  ∀ n ∈ ns, Starts N scope n

set_option hygiene false in
/-- Close that the places below a part of a step start at names of `N`: an
operand of the step `s`, whose children are `kids`, or a later step. -/
local macro "part" : tactic => `(tactic|
  first
    | exact more
    | exact one
    | exact one.kid (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    | exact more _ List.mem_cons_self
    | exact fun j hj => more j (List.mem_cons_of_mem _ hj)
    | exact one.kid (by simp_all)
    | exact more _ (by simp_all)
    | (intro j hj; exact more j (by simp_all)))

private theorem reach_operands (cl : WalkReach T G) (S : Bindings T act N) (prm : RowParams) (src : Source)
    {scope : List (String × String)} (fuel : Nat) :
    (∀ n (k : Held → Row P), Starts N scope n → (∀ h : Held, Within T h → G (k h)) →
      G (withAtom prm src act scope fuel n k)) ∧
    (∀ n (k : KeyedPlace → Row P), Starts N scope n → (∀ q : KeyedPlace, Within T q.borrowed → G (k q)) →
      G (withPlace prm src act scope fuel n k)) ∧
    (∀ (p : KeyedPlace) ss (k : KeyedPlace → Row P), AllStart N scope ss → Within T p.borrowed →
      (∀ q : KeyedPlace, Within T q.borrowed → G (k q)) →
      G (withSteps prm src act scope fuel p ss k)) ∧
    (∀ (r : RunBorrow) (k : Held → Row P),
      Starts N scope (r.holder.getD r.base) ∧ Starts N scope r.lo ∧ Starts N scope r.hi →
      (∀ h : Held, Within T h → G (k h)) →
      G (withRunOf prm src act scope fuel r k)) ∧
    (∀ (h : Held) s ss (k : KeyedPlace → Row P), Starts N scope s → AllStart N scope ss → Within T h →
      (∀ q : KeyedPlace, Within T q.borrowed → G (k q)) →
      G (withRangeStep prm src act scope fuel h s ss k)) ∧
    (∀ (h : Held) ss (k : KeyedPlace → Row P), AllStart N scope ss → Within T h →
      (∀ q : KeyedPlace, Within T q.borrowed → G (k q)) →
      G (withElement prm src act scope fuel h ss k)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;> exact cl.outside _
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k hn hk
      rw [withAtom]
      split
      · split
        · exact hk _ (owned_within _)
        · exact cl.outside _
      · next kids =>
        split
        · split
          · next look => exact cl.read (S.own (hn.saved kids (by assumption) look)) hk
          · exact cl.outside _
        · exact place _ _ (hn.kid (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self))
            fun q hq => cl.consume (ref_target hq) hk
      · next w p kids =>
        have hp : Starts N scope p :=
          (hn.kid (k := .node "borrow_expr" [w, p]) (by rw [kids]; exact List.mem_cons_self)).kid
            (List.mem_cons_of_mem _ List.mem_cons_self)
        cases run : runBorrow? p with
        | none =>
          dsimp only
          cases entries : entriesBorrow? (prm.key src) p with
          | some ends =>
            obtain ⟨m, set⟩ := ends
            exact place _ _ (hp.entries entries).1 fun q hq => place _ _ (hp.entries entries).2 fun s hs =>
              reach_mapEntries cl S hq hs hk
          | none =>
            dsimp only
            split
            · next measure =>
              split
              · next holder =>
                exact place _ _ ((hp.measured measure).holder holder) fun q hq => cl.read (ref_target hq) fun h hh =>
                  reach_entries cl S (fun _ _ hm hks => hk _ (ref_within hm hks)) hh
              · exact cl.outside _
            · split
              · next d chosen =>
                refine place _ _ (hp.descriptor chosen).1 fun q hq => ?_
                have next (i : Held) : G (withDescriptor d q i k) := by
                  unfold withDescriptor
                  repeat' first
                    | exact cl.outside _
                    | exact reach_run cl S hq hk
                    | (refine cl.read (S.under (p := q.place) _ (ref_target hq)) ?_; intro _ _)
                    | split
                split
                · next index => exact atom _ _ ((hp.descriptor chosen).2 _ index) fun i _ => next i
                · exact next _
              · exact place _ _ hp fun q hq => hk _ hq
        | some r => exact runOf _ _ (hp.run run) hk
      · have hp : ∀ p, n.kids = [p] → Starts N scope p := fun p e =>
          hn.kid (by rw [e]; exact List.mem_singleton.mpr rfl)
        split
        · next measure =>
          exact place _ _ ((hp _ (by assumption)).measured measure) fun q hq =>
            cl.read (S.under (p := q.place) _ (ref_target hq)) hk
        · next measure =>
          split
          · next run => exact runOf _ _ (((hp _ (by assumption)).measured measure).run run) fun h _ => reach_count cl hk h
          · split
            · next holder =>
              exact place _ _ (((hp _ (by assumption)).measured measure).holder holder) fun q hq => cl.read (ref_target hq) fun h _ =>
                reach_count cl hk h
            · exact cl.outside _
        · next measure =>
          split
          · next holder =>
            exact place _ _ (((hp _ (by assumption)).measured measure).holder holder) fun q hq => cl.read (ref_target hq) fun h hh =>
              reach_entries cl S (fun _ _ hm _ => cl.read hm hk) hh
          · exact cl.outside _
        · exact place _ _ (hp _ (by assumption)) fun q hq => cl.read (ref_target hq) hk
      · exact cl.outside _
    · intro n k hn hk
      rw [withPlace]
      split
      · next kids =>
        split
        · next found =>
          refine steps _ _ _ (fun s hs => hn.kid (by rw [kids]; exact List.mem_cons_of_mem _ hs))
            (ref_within (S.own ?_) fun _ no => (by cases no)) hk
          exact (hn _ (by rw [kids]; exact List.mem_cons_self)).1 _ (.refl _) _ found
        · split
          · exact steps _ _ _ (fun s hs => hn.kid (by rw [kids]; exact List.mem_cons_of_mem _ hs))
              (ref_within (S.constant _) fun _ no => (by cases no)) hk
          · exact cl.outside _
      · exact cl.outside _
    · intro p ss k hs hp hk
      cases ss with
      | nil =>
        rw [withSteps]
        exact hk p hp
      | cons s rest =>
        have one := hs s List.mem_cons_self
        have more : AllStart N scope rest := fun j hj => hs j (List.mem_cons_of_mem _ hj)
        clear hs
        simp only [withSteps, withSlot, withField]
        generalize kids : s.kids = ks
        repeat' first
          | exact cl.outside _
          | exact steps _ _ _ (by part) (ref_within (S.under (p := p.place) _ (ref_target hp)) (keys_within hp)) hk
          | exact steps _ _ _ (by part)
              (ref_within (deref_within (by assumption) (by assumption)) (keys_within (by assumption))) hk
          | exact steps _ _ _ (by part) (ref_within (S.frozen _) (keys_within hp)) hk
          | exact range _ _ _ _ (by part) (by part) (by assumption) hk
          | exact element _ _ _ (by part) (by assumption) hk
          | (refine cl.read (S.under (p := p.place) _ (ref_target hp)) ?_; intro h hh)
          | (refine cl.read (ref_target hp) ?_; intro h hh)
          | (refine reach_keyBytes cl
              (fun q hq => (by assumption : Within T _) q (range_places.mpr (.inl hq))) ?_; intro _)
          | (refine atom _ _ (by part) ?_; intro _ _)
          | split
    · intro r k hr hk
      rw [withRunOf]
      exact place _ _ hr.1 fun q hq => reach_runBase cl hq fun base hb =>
        atom _ _ hr.2.1 fun lo _ => atom _ _ hr.2.2 fun hi _ => reach_run cl S hb hk
    · intro h s ss k hs more hh hk
      rw [withRangeStep]
      split
      · next ends =>
        exact atom _ _ (hs.ends ends).1 fun lo _ => atom _ _ (hs.ends ends).2 fun hi _ =>
          reach_run cl S hh fun run hr => element _ _ _ more hr hk
      · exact cl.outside _
    · intro h ss k hs hh hk
      cases ss with
      | nil =>
        rw [withElement]
        exact cl.outside _
      | cons s rest =>
        have one := hs s List.mem_cons_self
        have more : AllStart N scope rest := fun j hj => hs j (List.mem_cons_of_mem _ hj)
        clear hs
        rw [withElement]
        generalize kids : s.kids = ks
        repeat' first
          | exact cl.outside _
          | exact steps _ _ _ (by part) (ref_within (deref_within (by assumption) hh) (keys_within hh)) hk
          | (refine atom _ _ (by part) ?_; intro _ _)
          | split

variable {prm : RowParams} {src : Source} {scope : List (String × String)} {fuel : Nat} {fresh : Bool}

theorem reach_withAtom (S : Names T act N) (hs : ScopeOf N scope) {n : Tree} {k : Held → Row P}
    (hk : ∀ h : Held, Within T h → RowReach T Got fresh (k h)) :
    RowReach T Got fresh (withAtom prm src act scope fuel n k) :=
  (reach_operands reach_closed S.toBindings prm src fuel).1 n k (.of hs) hk

theorem reach_withPlace (S : Names T act N) (hs : ScopeOf N scope) {n : Tree} {k : KeyedPlace → Row P}
    (hk : ∀ q : KeyedPlace, T q.place → Within T q.borrowed → RowReach T Got fresh (k q)) :
    RowReach T Got fresh (withPlace prm src act scope fuel n k) :=
  (reach_operands reach_closed S.toBindings prm src fuel).2.1 n k (.of hs) fun q hq => hk q (ref_target hq) hq

private theorem reach_withHandles (S : Names T act N) (hs : ScopeOf N scope) {ps : List Tree} {k : List ObjId → Row P}
    (hk : ∀ os, (∀ o ∈ os, Got o) → RowReach T Got true (k os)) :
    RowReach T Got true (withHandles prm src act scope fuel ps k) := by
  induction ps generalizing k with
  | nil =>
    rw [withHandles]
    exact hk [] fun _ no => by cases no
  | cons p ps ih =>
    rw [withHandles]
    refine reach_withPlace S hs fun q hq _ => .read hq fun h _ got => ?_
    split
    · rename_i o
      refine ih fun os hos => hk (_ :: os) fun i hi => ?_
      rcases List.mem_cons.mp hi with rfl | hi
      · exact got rfl _ rfl
      · exact hos i hi
    · exact .outside _

/-- As `reach_withAtoms`, where the scope is known only for the names the atoms
are written with. -/
theorem reach_atomsAt (S : Bindings T act N) {ns : List Tree} {k : List Held → Row P} (starts : AllStart N scope ns)
    (hk : ∀ vs : List Held, (∀ v ∈ vs, Within T v) → RowReach T Got fresh (k vs)) :
    RowReach T Got fresh (withAtoms prm src act scope fuel ns k) := by
  induction ns generalizing k with
  | nil =>
    rw [withAtoms]
    exact hk [] noValues
  | cons n ns ih =>
    rw [withAtoms]
    exact (reach_operands reach_closed S prm src fuel).1 _ _ (starts n List.mem_cons_self) fun v hv =>
      ih (fun m hm => starts m (List.mem_cons_of_mem _ hm)) fun vs hvs => hk (v :: vs) (consValues hv hvs)

theorem reach_withAtoms (S : Names T act N) (hs : ScopeOf N scope) {ns : List Tree} {k : List Held → Row P}
    (hk : ∀ vs : List Held, (∀ v ∈ vs, Within T v) → RowReach T Got fresh (k vs)) :
    RowReach T Got fresh (withAtoms prm src act scope fuel ns k) :=
  reach_atomsAt S.toBindings (fun _ _ => .of hs) hk

theorem reach_argsAt (S : Bindings T act N) {as : List (String × Tree)} (starts : AllStart N scope (as.map (·.2)))
    {k : List (String × Held) → Row P} (hk : ∀ args, ArgsWithin T args → RowReach T Got fresh (k args)) :
    RowReach T Got fresh (withArgs prm src act scope fuel as k) := by
  unfold withArgs
  refine reach_atomsAt S starts fun vs hvs => hk _ fun a ha => ?_
  obtain ⟨x, v⟩ := a
  exact hvs v (List.of_mem_zip ha).2

theorem reach_withArgs (S : Names T act N) (hs : ScopeOf N scope) {as : List (String × Tree)}
    {k : List (String × Held) → Row P} (hk : ∀ args, ArgsWithin T args → RowReach T Got fresh (k args)) :
    RowReach T Got fresh (withArgs prm src act scope fuel as k) :=
  reach_argsAt S.toBindings (fun _ _ => .of hs) hk

private theorem reach_exchange {a b : Place} {ka kb : List Place} {next : Row P}
    (h : ∀ v ∈ [Held.ref a ka, Held.ref b kb], Within T v) (hn : RowReach T Got false next) :
    RowReach T Got fresh (Row.exchange a b next) := by
  have ha := ref_target (h (Held.ref a ka) List.mem_cons_self)
  have hb := ref_target (h (Held.ref b kb) (List.mem_cons_of_mem _ List.mem_cons_self))
  unfold Row.exchange
  exact .read ha fun x hx _ => .read hb fun y hy _ => .write ha hy (.write hb hx hn)

private theorem reach_fromResult {r : Except String Owned} {k : Held → Row P}
    (hk : ∀ h : Held, Within T h → RowReach T Got fresh (k h)) : RowReach T Got fresh (fromResult r k) := by
  cases r with
  | ok v => exact hk _ (owned_within v)
  | error why => exact .outside why

/-- An expression may exchange two places, so what comes after it may follow a
write. -/
theorem reach_withExpr (S : Names T act N) (hs : ScopeOf N scope) {e : Tree} {k : Held → Row P}
    (hk : ∀ (after : Bool) (h : Held), Within T h → RowReach T Got after (k h)) :
    RowReach T Got fresh (withExpr prm src act scope fuel e k) := by
  simp only [withExpr]
  repeat' first
    | exact .outside _
    | exact hk _ _ (owned_within _)
    | exact reach_withAtom S hs (hk _)
    | exact reach_fromResult (hk _)
    | exact reach_exchange (by assumption) (hk _ _ (owned_within _))
    | (refine reach_withAtoms S hs ?_; intro _ _)
    | split

theorem reach_withExprs (S : Names T act N) (hs : ScopeOf N scope) {es : List Tree} {k : List Held → Row P}
    (hk : ∀ (after : Bool) (vs : List Held), (∀ v ∈ vs, Within T v) → RowReach T Got after (k vs)) :
    RowReach T Got fresh (withExprs prm src act scope fuel es k) := by
  induction es generalizing k fresh with
  | nil =>
    rw [withExprs]
    exact hk _ [] noValues
  | cons e es ih =>
    rw [withExprs]
    exact reach_withExpr S hs fun _ h hh => ih fun after vs hvs => hk after (h :: vs) (consValues hh hvs)

private theorem reach_takeOne {p : Place} {copy : Option Bool} {k : Held → Row P} (hp : T p)
    (hk : ∀ h : Held, Within T h → RowReach T Got fresh (k h)) : RowReach T Got fresh (takeOne p copy k) := by
  cases copy with
  | none => exact .outside _
  | some copy =>
    cases copy with
    | false => exact .consume hp hk
    | true => exact .read hp fun h hh _ => hk h hh

private theorem reach_takeHeld {ps : List (Place × Option Bool)} {k : List Held → Row P} (hp : ∀ e ∈ ps, T e.1)
    (hk : ∀ hs : List Held, (∀ v ∈ hs, Within T v) → RowReach T Got fresh (k hs)) :
    RowReach T Got fresh (takeHeld ps k) := by
  induction ps generalizing k with
  | nil => exact hk [] noValues
  | cons e ps ih =>
    exact reach_takeOne (hp e List.mem_cons_self) fun h hh =>
      ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) fun hs hhs => hk (h :: hs) (consValues hh hhs)

private theorem reach_takeUpdated (S : Names T act N) (hs : ScopeOf N scope) {place : Tree} {moves : Bool}
    {enter : Place → Held → Row P}
    (hk : ∀ q : Place, T q → ∀ h : Held, Within T h → RowReach T Got fresh (enter q h)) :
    RowReach T Got fresh (takeUpdated prm src act scope fuel place moves enter) := by
  unfold takeUpdated
  refine reach_withPlace S hs fun q hq _ => ?_
  split
  · exact .consume hq (hk q.place hq)
  · exact .read hq fun h hh _ => hk q.place hq h hh

private theorem reach_propagate {outcome : Owned → Except String (Bool × Owned)} {onOk : Owned → Row P}
    {onErr : Held → Row P} (ok : ∀ x, RowReach T Got fresh (onOk x))
    (err : ∀ h : Held, Within T h → RowReach T Got fresh (onErr h)) (h : Held) :
    RowReach T Got fresh (propagateCont outcome onOk onErr h) := by
  cases h with
  | owned v =>
    simp only [propagateCont]
    split
    · exact ok _
    · exact err _ (owned_within _)
    · exact .outside _
  | ref _ _ => exact .outside _
  | range _ _ _ => exact .outside _

private theorem reach_writeAll {writes : List (Place × Held)} {next : Row P}
    (hw : ∀ w ∈ writes, T w.1 ∧ Within T w.2) (h : ∀ after, RowReach T Got after next) :
    RowReach T Got fresh (writeAll writes next) := by
  induction writes generalizing fresh with
  | nil => exact h _
  | cons w ws ih =>
    obtain ⟨p, v⟩ := w
    have one := hw (p, v) List.mem_cons_self
    exact .write one.1 one.2 (ih fun x hx => hw x (List.mem_cons_of_mem _ hx))

end Operands

/-- The test read off a row that evaluates a guard. -/
theorem rowTest_reach {fresh : Bool} {row : Row Bool} (h : RowReach T (fun _ => True) fresh row) : TestReach T (rowTest row) := by
  induction h with
  | read at_ _ ih => exact .read at_ fun h hh => ih h hh fun _ _ _ => trivial
  | consume => exact .outside _
  | write => exact .outside _
  | outside why => exact .outside _
  | @finish fresh c _ =>
    cases c <;> first
      | exact .result _
      | exact .outside _

/-! ## The construct table's rows -/

section Rows

variable {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source} {scope : List (String × String)}
  {fuel : Nat} {f : SourceFn} {fresh : Bool}

theorem boundArgs_within {refs : List String} {args : List (String × Held)} (h : ArgsWithin T args) :
    ArgsWithin T (boundArgs refs args) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact h b (List.mem_filter.mp hb).1

theorem passArgs_within : ∀ {ps : List (String × PassMode)} {hs : List Held} {args : List (String × Held)},
    passArgs ps hs = .ok args → (∀ v ∈ hs, Within T v) → ArgsWithin T args
  | [], [], _, h, _ => by
    cases h
    intro a ha
    cases ha
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | (x, mode) :: ps, v :: hs, args, h, within => by
    rw [passArgs] at h
    split at h
    · cases h
    · rename_i rest found
      have more := passArgs_within found fun v hv => within v (List.mem_cons_of_mem _ hv)
      have first := within _ List.mem_cons_self
      split at h
      all_goals first
        | (cases h; done)
        | (cases h
           intro a ha
           rcases List.mem_cons.mp ha with rfl | ha
           · exact first
           · exact more a ha)

private theorem reach_withPassed {ps : List (String × PassMode)} {hs : List Held} {k : List (String × Held) → Row P}
    (values : ∀ v ∈ hs, Within T v) (hk : ∀ args, ArgsWithin T args → RowReach T Got fresh (k args)) :
    RowReach T Got fresh (withPassed ps hs k) := by
  unfold withPassed
  split
  · exact hk _ (boundArgs_within (passArgs_within (by assumption) values))
  · exact .outside _

private theorem written_within {args : List (String × Held)} (h : ArgsWithin T args) {writes : List String} :
    ∀ p ∈ writes.flatMap fun x => ((args.lookup x).bind (·.targets)).getD [], T p := by
  intro p hp
  obtain ⟨x, _, hp⟩ := List.mem_flatMap.mp hp
  cases found : args.lookup x with
  | none =>
    rw [found] at hp
    exact absurd hp (by simp)
  | some v =>
    rw [found] at hp
    obtain ⟨a, ha, rfl⟩ := SourceNames.lookup_mem found
    exact h a ha p (List.mem_append_left _ hp)

private theorem reach_enterTarget {t : CallTarget} {hs : List Held} (values : ∀ v ∈ hs, Within T v) {dest : Place}
    (hd : T dest) {resume : Option P} : RowReach T Got fresh (enterTarget mk t hs dest resume) := by
  unfold enterTarget
  refine reach_withPassed values fun args ha => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    cases kind : t.kind with
    | supplied entry => exact finishCall ha (oneDest hd)
    | host fn writes ends =>
      dsimp only
      repeat' first
        | exact .outside _
        | exact finishHost hd (written_within ha)
        | exact finishQuiet rfl rfl rfl trivial trivial
        | split

theorem reach_targetRow (S : Names T act N) (hs : ScopeOf N scope) {t : CallTarget} {as : List Tree} {dest : Place}
    (hd : T dest) {resume : Option P} :
    RowReach T Got fresh (targetRow mk prm src act scope fuel t as dest resume) :=
  reach_withAtoms S hs fun _ values => reach_enterTarget values hd

private theorem reach_targetUpdateRow (S : Names T act N) (hs : ScopeOf N scope) {u : TargetUpdate}
    {resume : Option P} : RowReach T Got fresh (targetUpdateRow mk prm src act scope fuel u resume) := by
  unfold targetUpdateRow
  exact reach_takeUpdated S hs fun _ hq _ hv => reach_withAtoms S hs fun _ values =>
    reach_enterTarget (consValues hv values) hq

private theorem reach_startTargetRow (S : Names T act N) (hs : ScopeOf N scope) {t : CallTarget} {as : List Tree}
    {dest : Option Place} (hd : ∀ p, dest = some p → T p) {resume : Option P} :
    RowReach T Got fresh (startTargetRow mk prm src act scope fuel t as dest resume) := by
  unfold startTargetRow
  refine reach_withAtoms S hs fun _ values => reach_withPassed values fun args ha => ?_
  repeat' first
    | exact .outside _
    | exact finishStart ha hd
    | split

theorem reach_callAt (S : Bindings T act N) {g : SourceFn} {as : List (String × Tree)}
    (starts : AllStart N scope (as.map (·.2))) {dests : List Place} {resume : Option P} (hd : ∀ p ∈ dests, T p) :
    RowReach T Got fresh (callRow mk prm src act scope fuel g as dests resume) := by
  unfold callRow
  refine reach_argsAt S starts fun args ha => ?_
  cases resume with
  | none => exact .outside _
  | some r => exact finishCall (boundArgs_within ha) hd

theorem reach_callRow (S : Names T act N) (hs : ScopeOf N scope) {g : SourceFn} {as : List (String × Tree)}
    {dests : List Place} {resume : Option P} (hd : ∀ p ∈ dests, T p) :
    RowReach T Got fresh (callRow mk prm src act scope fuel g as dests resume) :=
  reach_callAt S.toBindings (fun _ _ => .of hs) hd

private theorem reach_updateRow (S : Names T act N) (hs : ScopeOf N scope) {u : UpdateCall} {resume : Option P} :
    RowReach T Got fresh (updateRow mk prm src act scope fuel u resume) := by
  unfold updateRow
  have enter : ∀ v : Held, Within T v → ∀ args, ArgsWithin T args → ArgsWithin T ((u.param, v) :: args) := by
    intro v hv args ha a mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact hv
    · exact ha a mem
  refine reach_takeUpdated S hs fun q hq v hv => reach_withArgs S hs fun args ha => ?_
  cases resume with
  | none => exact .outside _
  | some r => exact finishCall (boundArgs_within (enter v hv _ ha)) (oneDest hq)

private theorem reach_apply {op : ObjectOp} {h : Held} {dest : Place} {next : P} (hh : Within T h) (hd : T dest) :
    RowReach T Got true (op.apply h dest next) := by
  cases op with
  | create kind walk =>
    cases h with
    | owned v => exact finishCreate hd
    | ref _ _ => exact .outside _
    | range _ _ _ => exact .outside _
  | share =>
    cases h with
    | owned v => exact .outside _
    | range _ _ _ => exact .outside _
    | ref q ks =>
      simp only [ObjectOp.apply]
      refine .read (ref_target hh) fun x _ got => ?_
      split
      · exact finishShare hd (got rfl _ rfl)
      · exact .outside _

/-- The releases of named bindings are at places of `T`. -/
private theorem released (S : Names T act N) (rd : ReleasesNamed prm) {pt : SourcePt} {gone : List String}
    (names : NamesOf N gone) : ∀ e ∈ prm.release pt act gone, T e.1 := by
  intro e he
  obtain ⟨x, hx, path, eq⟩ := rd.release _ _ _ e he
  rw [eq]
  exact S.under (p := Place.binding act x) path (S.own (names x hx))

private theorem reach_tailRow (S : Names T act N) (rd : ReleasesNamed prm) (hs : ScopeOf N scope) {pt : SourcePt}
    (here : PointNames N f pt.pos) {as : List Tree} :
    RowReach T Got fresh (tailRow mk prm src posInfo pt act scope fuel f as) := by
  unfold tailRow
  exact reach_withAtoms S hs fun _ values => reach_withPassed values fun args ha =>
    finishTail ha (released S rd (here.point _))

/-- The bindings an edge leaves are in scope where it starts, or are those it
establishes. -/
theorem leaving_names {fromPos toPos : SPos} {fromPhase toPhase : Nat} {established : List String}
    (at_ : PointNames N f fromPos) (est : NamesOf N established) :
    NamesOf N (leavingRootsBy posInfo f fromPos fromPhase toPos toPhase established) := by
  intro b hb
  have here := at_.point fromPhase
  unfold leavingRootsBy at hb
  dsimp only at hb
  have hb := (List.mem_filter.mp hb).1
  split at hb
  · exact est b hb
  · rcases List.mem_append.mp hb with hb | hb
    · exact est b hb
    · repeat' split at hb
      all_goals first
        | exact here b hb
        | exact here b (List.mem_of_mem_drop hb)
        | (rcases List.mem_append.mp hb with hb | hb
           · exact here b ((List.takeWhile_sublist _).subset hb)
           · rcases List.mem_cons.mp hb with rfl | hb
             · exact at_.init _ (by assumption) (eq_of_beq (by assumption)) _ _ (by assumption)
             · exact here b (List.mem_of_mem_drop hb))

private theorem same {rel left : List (Place × (Owned → List ObjId))} (h : ∀ e ∈ rel, T e.1) (e : rel = left) :
    ∀ e ∈ left, T e.1 := e ▸ h

private theorem noDests : ∀ p ∈ ([] : List Place), T p := fun _ mem => by cases mem

theorem reach_edge (S : Names T act N) (rd : ReleasesNamed prm) {fromPos : SPos} (at_ : PointNames N f fromPos)
    {ph : Nat} {established : List String} {target : Option Arrival} {first : List (Place × (Owned → List ObjId))}
    {own : List String} (est : NamesOf N established) (owes : ∀ e ∈ first, T e.1) :
    RowReach T Got fresh (edge mk prm posInfo f act fromPos ph established target first own) := by
  unfold edge
  split
  · exact .outside _
  · have releases : ∀ pt gone, NamesOf N gone → ∀ e ∈ first ++ prm.release pt act gone, T e.1 :=
      fun _ _ names e he => (List.mem_append.mp he).elim (owes e) (released S rd names e)
    dsimp only
    split
    · exact finishQuiet rfl rfl rfl trivial trivial
    · first
        | exact finishExit (releases _ _ (leaving_names at_ est))
        | exact finishExit (same (releases _ _ (leaving_names at_ est)) (by assumption))

private theorem noNames : NamesOf N [] := fun _ mem => by cases mem

private theorem taken_names (S : Names T act N) {caller : String} {s : Tree} {pos : SPos} :
    NamesOf N (takenNames prm src caller s pos) := by
  unfold takenNames
  split
  · split
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact S.hidden _ _
    · exact noNames
  · exact noNames

private theorem takenIf (S : Names T act N) {c : Prop} [Decidable c] {caller : String} {s : Tree} {pos : SPos} :
    NamesOf N (if c then takenNames prm src caller s pos else []) := by
  split
  · exact taken_names S
  · exact noNames

private theorem return_names (S : Names T act N) {pos : SPos} (at_ : PointNames N f pos) {caller : String} {s : Tree}
    {ph now : Nat} : NamesOf N (returnScope posInfo f s pos ph (takenAt prm src caller f.body s pos now)) := by
  intro x hx
  unfold returnScope at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact takenIf S (c := (now == 1 || (now == 9 && (atomicAround f.body pos).isNone)) = true) x hx
  · exact at_.point ph x (List.mem_filter.mp hx).1

private theorem noReleases : ∀ e ∈ ([] : List (Place × (Owned → List ObjId))), T e.1 :=
  fun _ mem => by cases mem

private theorem oneRelease {p : Place} {walk : Owned → List ObjId} (h : T p) : ∀ e ∈ [(p, walk)], T e.1 := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact h

private theorem hiddens (S : Names T act N) {n : Nat} {pos : SPos} {g : Nat → String} :
    ∀ p ∈ (List.range n).map fun i => Place.binding act (hiddenName (g i) pos), T p := by
  intro p hp
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  exact S.own (S.hidden _ _)

private theorem namedReleases (S : Names T act N) {n : Nat} {pos : SPos} {g : Nat → String}
    {walks : List (Owned → List ObjId)} :
    ∀ e ∈ (((List.range n).map fun i => hiddenName (g i) pos).map (Place.binding act)).zip walks, T e.1 := by
  intro e he
  obtain ⟨p, w⟩ := e
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.of_mem_zip he).1
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  exact S.own (S.hidden _ _)

private theorem keptWrites (S : Names T act N) {n : Nat} {pos : SPos} {g : Nat → String} {hs : List Held}
    (h : ∀ v ∈ hs, Within T v) :
    ∀ w ∈ ((List.range n).map fun i => Place.binding act (hiddenName (g i) pos)).zip hs, T w.1 ∧ Within T w.2 := by
  intro w hw
  obtain ⟨p, v⟩ := w
  obtain ⟨left, right⟩ := List.of_mem_zip hw
  exact ⟨hiddens S p left, h v right⟩

private theorem keptTaken (S : Names T act N) {n : Nat} {pos : SPos} {g : Nat → String} {copies : Nat → Option Bool} :
    ∀ e ∈ (((List.range n).map fun i => Place.binding act (hiddenName (g i) pos)).zip (List.range n)).map
      (fun (p, i) => (p, copies i)), T e.1 := by
  intro e he
  obtain ⟨⟨p, i⟩, mem, rfl⟩ := List.mem_map.mp he
  exact hiddens S p (List.of_mem_zip mem).1

private theorem listTaken (S : Names T act N) {n : Nat} {copies : Nat → Option Bool} :
    ∀ e ∈ (List.range n).map fun i => (listSlot act i, copies i), T e.1 := by
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact S.own (S.slot i)

/-- The bindings the parts of a packed result go to. -/
private theorem packedWrites {dests : List Place} (h : ∀ p ∈ dests, T p) {vs : List Owned} :
    ∀ w ∈ dests.zip (vs.map Held.owned), T w.1 ∧ Within T w.2 := by
  intro w hw
  obtain ⟨p, v⟩ := w
  obtain ⟨left, right⟩ := List.of_mem_zip hw
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp right
  exact ⟨h p left, owned_within o⟩

private theorem listBindings (S : Names T act N) {pos : SPos} (at_ : PointNames N f pos) {s : Tree} (hc : s.Clean) :
    ∀ p ∈ (bindsAfter s).map fun x => Place.binding act (binderName x pos), T p := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact S.own (at_.here x (.inl (SourceNames.bindsAfter hc x hx)))

private theorem nowhere : ∀ q, (none : Option KeyedPlace) = some q → Within T q.borrowed := fun _ e => by cases e

private theorem selected {p : KeyedPlace} (h : Within T p.borrowed) :
    ∀ q, some p = some q → Within T q.borrowed := fun _ e => by
  cases e
  exact h

/-- The bindings an arm writes. -/
private theorem armWrites (S : Names T act N) {pos : SPos} (at_ : PointNames N f pos) {s : Tree} (hc : s.Clean)
    {arms : List Tree} (ha : arms = armsOf s) {k : Nat} {v : Owned}
    {through : Option KeyedPlace} (ht : ∀ q, through = some q → Within T q.borrowed) :
    ∀ w ∈ (match arms[k]?, (arms[k]?.bind fun a => firstLeaf? a.kids) with
      | some a, some _ =>
        match prm.arm src a with
        | some (_, fields) =>
          (armBinders a).filterMap fun (fld, b) =>
            (fields.findIdx? (· == fld)).bind fun i =>
              ((partsOf v)[i]?.bind id).map fun pv =>
                (Place.binding act (binderName b (pos ++ [k])), match through with
                  | some q => (q.below [i]).borrowed
                  | none => Held.owned pv)
        | _ => []
      | _, _ => [] : List (Place × Held)), T w.1 ∧ Within T w.2 := by
  subst ha
  intro w hw
  split at hw
  · next arm _ =>
    split at hw
    · obtain ⟨⟨fld, b⟩, hb, e⟩ := List.mem_filterMap.mp hw
      obtain ⟨i, _, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨pv, _, rfl⟩ := Option.map_eq_some_iff.mp e
      have named := SourceNames.armBinders (SourceNames.armsOf hc _ (List.mem_of_getElem? arm)) (fld, b) hb
      refine ⟨S.own (at_.block b k named), ?_⟩
      cases through with
      | none => exact owned_within pv
      | some q =>
        exact ref_within (S.under (p := q.place) _ (ref_target (ht q rfl))) (keys_within (ht q rfl))
    · cases hw
  · cases hw

/-- The bindings a destructuring writes. -/
private theorem partWrites (S : Names T act N) {pos : SPos} (at_ : PointNames N f pos) {s : Tree} (hc : s.Clean)
    {v : Owned} {fields : List String} :
    ∀ w ∈ (match s.kids.find? (·.prod == "fieldbind_list") with
        | some fl => (fl.kids.filter (·.prod == "fieldbind")).filterMap fun fb =>
            match fb.kids with
            | [.leaf fld, _, .leaf b] => some (fld.text, b.text)
            | _ => none
        | none => [] : List (String × String)).filterMap fun (fld, b) =>
          (fields.findIdx? (· == fld)).bind fun i =>
            ((partsOf v)[i]?.bind id).map fun pv => (Place.binding act (binderName b pos), Held.owned pv),
      T w.1 ∧ Within T w.2 := by
  intro w hw
  obtain ⟨⟨fld, b⟩, hb, e⟩ := List.mem_filterMap.mp hw
  obtain ⟨i, _, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨pv, _, rfl⟩ := Option.map_eq_some_iff.mp e
  suffices named : OpenName b from ⟨S.own (at_.here b (.inl named)), owned_within pv⟩
  split at hb
  · rename_i fl at_
    obtain ⟨fb, hfb, e⟩ := List.mem_filterMap.mp hb
    have fc := SourceNames.kid (SourceNames.found hc at_) (List.mem_filter.mp hfb).1
    try dsimp only at e
    split at e
    · rename_i eq
      cases e
      exact SourceNames.leaf (SourceNames.kid fc (by rw [eq]; simp))
    · cases e
  · cases hb

/-- What an atomic statement writes: a reference to a state in each of its
bindings. -/
private theorem stateWrites (S : Names T act N) {pos : SPos} (at_ : PointNames N f pos) {s : Tree} (hc : s.Clean)
    {os : List ObjId} :
    ∀ w ∈ ((atomicTargets s).zip os).map fun t =>
        (Place.binding act (binderName t.1.1 (pos ++ [0])), Held.ref ⟨.state t.2, []⟩), T w.1 ∧ Within T w.2 := by
  intro w hw
  obtain ⟨⟨t, o⟩, ht, rfl⟩ := List.mem_map.mp hw
  exact ⟨S.own (at_.block _ 0 (SourceNames.atomicTargets hc t (List.of_mem_zip ht).1)),
    ref_within (S.state o) fun _ no => (by cases no)⟩

/-- The guard of an atomic statement reads in the scope of the statement's
block. -/
theorem header_reach (S : Names T act N) {pt : SourcePt} {pi : PosInfo} (at_ : PointNames N f pt.pos)
    (hc : pi.stmt.Clean) (hs : ScopeOf N pi.scope) {readOnly : Bool} (vs : List Held) :
    TestReach T ((atomicHeader prm src pt act pi readOnly).test vs) := by
  have bound : ScopeOf N (boundIn pi.stmt 0 (pt.pos ++ [0]) ++ pi.scope) := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact at_.block x 0 (SourceNames.bindsIn hc 0 x (List.mem_reverse.mp hx))
    · exact hs e he
  unfold atomicHeader
  dsimp only
  split
  · refine rowTest_reach (fresh := true) (reach_withExpr S bound fun after h _ => ?_)
    split
    · exact finishQuiet rfl rfl rfl trivial trivial
    · exact finishQuiet rfl rfl rfl trivial trivial
    · exact .outside _
  · exact .result _

/-- What an atomic statement ends its row with: it begins on the object of the
handle it is to share, with the others beside it. -/
private theorem finishAtomic (S : Names T act N) {pt : SourcePt} {pi : PosInfo} (at_ : PointNames N f pt.pos)
    (hc : pi.stmt.Clean) (hs : ScopeOf N pi.scope) {readOnly : Bool} {os : List ObjId} {k : Nat} {o : ObjId} {next : P}
    (got : ∀ i ∈ os, Got i) (at_k : os[k]? = some o) :
    RowReach T Got fresh
      (.finish (.atomicBegin o { atomicHeader prm src pt act pi readOnly with beside := os.eraseIdx k } next)) := by
  refine finishBegin (os := os) (k := k) got at_k rfl rfl fun vs => ?_
  exact header_reach (prm := prm) (src := src) (readOnly := readOnly) S at_ hc hs vs

private theorem spawnedOf {s : Tree} {x : String} {ck : List Tree} (e : spawnBinding? s = some (x, ck))
    (h : s.Clean) : OpenName x := SourceNames.spawned h e

/-- Close that a name a statement binds is one of the source. -/
local macro "name_open" : tactic => `(tactic|
  first
    | with_reducible exact SourceNames.letName (by assumption)
    | with_reducible exact SourceNames.binder (by assumption) _
    | exact SourceNames.letName (by assumption)
    | exact SourceNames.binder (by assumption) _
    | (rename_i h
       repeat' split at h
       all_goals first
         | (cases h; done)
         | (cases h
            exact spawnedOf (by assumption) (by assumption))))

/-- Close that a place a statement's row names is of `T`. The receiver a `give`
delivers to is named by `$init`. -/
local macro "place_reach" S:term:max at_:term:max init:term:max : tactic => `(tactic|
  first
    | with_reducible assumption
    | with_reducible exact (Names.toBindings $S).own (Names.hidden $S _ _)
    | with_reducible exact (Names.toBindings $S).own (Names.displaced $S)
    | with_reducible exact (Names.toBindings $S).own ($init (by assumption) _ _ (by assumption))
    | exact (Names.toBindings $S).own (PointNames.here $at_ _ (.inl (by name_open)))
    | exact (Names.toBindings $S).own (PointNames.block $at_ _ _ (by name_open))
    | exact (Names.toBindings $S).own (Names.hidden $S _ _)
    | exact (Names.toBindings $S).own ($init (by assumption) _ _ (by assumption))
    | assumption)

/-- Close that a value a statement's row writes names places of `T`. -/
local macro "value_reach" : tactic => `(tactic|
  first
    | with_reducible assumption
    | exact owned_within _
    | assumption)

set_option maxHeartbeats 16000000 in
private theorem stmtRow_reach (S : Names T act N) (rd : ReleasesNamed prm) {pt : SourcePt} {pi : PosInfo}
    (at_ : PointNames N f pt.pos) (hc : pi.stmt.Clean) (hs : ScopeOf N pi.scope)
    (give : pi.stmt.prod = "give_stmt" → ∀ q x, enclosingInit f.body pt.pos = some (q, x) → N (binderName x q)) :
    RowReach T Got true (stmtRow mk prm src posInfo pt act f pi) := by
  simp only [stmtRow, routeReturn]
  refine reach_ite (reach_edge S rd at_ (taken_names S) noReleases) ?_
  repeat' first
    | with_reducible exact .outside _
    | (with_reducible refine finishing ?_
       first
         | with_reducible exact finishRet
         | with_reducible exact finishExit (released S rd (return_names S at_))
         | with_reducible exact finishExit noReleases
         | exact finishQuiet rfl rfl rfl trivial trivial
         | exact finishJoinOne (by place_reach S at_ give)
         | exact finishStart (by assumption) noDest
         | exact finishStart (by assumption) (someDest (by place_reach S at_ give))
         | exact finishExit (oneRelease (by place_reach S at_ give))
         | exact finishExit (released S rd (return_names S at_))
         | exact finishAtomic S at_ hc hs (by assumption) (by assumption)
         | dsimp only
         | split)
    | (with_reducible refine reach_edge S rd at_ ?_ ?_
       · first
           | with_reducible exact noNames
           | exact taken_names S
           | exact takenIf S
           | exact noNames
       · first
           | with_reducible exact noReleases
           | exact namedReleases S
           | exact oneRelease (by place_reach S at_ give))
    | (with_reducible refine reach_callRow S hs ?_
       first
         | with_reducible exact noDests
         | exact hiddens S
         | exact listBindings S at_ hc
         | exact oneDest (by place_reach S at_ give))
    | with_reducible exact reach_updateRow S hs
    | with_reducible exact reach_tailRow S rd hs at_
    | (with_reducible refine reach_targetRow S hs ?_
       place_reach S at_ give)
    | (with_reducible refine reach_startTargetRow S hs ?_
       first
         | exact noDest
         | exact someDest (by place_reach S at_ give))
    | with_reducible exact reach_targetUpdateRow S hs
    | (with_reducible refine reach_apply ?_ ?_
       · assumption
       · place_reach S at_ give)
    | (with_reducible refine reach_propagate ?_ ?_ _ <;> intros)
    | (with_reducible refine reach_writeAll ?_ ?_
       · first
           | with_reducible exact keptWrites S (by assumption)
           | with_reducible exact keptWrites S (consValues (by value_reach) noValues)
           | exact armWrites S at_ hc rfl (through := none) nowhere
           | exact armWrites S at_ hc rfl (through := some _) (selected (by assumption))
           | exact stateWrites S at_ hc
           | exact partWrites S at_ hc
           | exact packedWrites (listBindings S at_ hc)
       intro _)
    | (with_reducible refine .write ?_ ?_ ?_
       · place_reach S at_ give
       · value_reach)
    | (with_reducible refine reach_takeHeld ?_ ?_
       · first
           | exact keptTaken S
           | exact listTaken S
       intro _ _)
    | (with_reducible refine reach_takeOne ?_ ?_
       · place_reach S at_ give
       intro _ _)
    | (with_reducible refine .consume ?_ ?_
       · place_reach S at_ give
       intro _ _)
    | (with_reducible refine .read ?_ ?_
       · place_reach S at_ give
       intro _ _ _)
    | (with_reducible refine reach_withArgs S hs ?_; intro _ _)
    | (with_reducible refine reach_withHandles S hs ?_; intro _ _)
    | (with_reducible refine reach_withPlace S hs ?_; intro _ _ _)
    | (with_reducible refine reach_withAtom S hs ?_; intro _ _)
    | (with_reducible refine reach_withExpr S hs ?_; intro _ _ _)
    | (with_reducible refine reach_withExprs S hs ?_; intro _ _ _)
    | dsimp only
    | split

private theorem holdRow_reach (S : Names T act N) (rd : ReleasesNamed prm) {pt : SourcePt} {pi : PosInfo} {m : PartMove}
    (at_ : PointNames N f pt.pos) (hs : ScopeOf N pi.scope) (names : ∀ a ∈ m.held, SourceNames.HoldName a.1)
    (ended : NamesOf N m.ended) (second : Nat) :
    RowReach T Got fresh (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · rename_i rest left
    have places : ∀ e ∈ rest, T e.1 := by
      intro e he
      obtain ⟨x, hx, path, eq⟩ := rd.remaining _ _ _ _ left e he
      rw [eq]
      exact S.under (p := Place.binding act x) path (S.own (ended x hx))
    revert names
    generalize m.held = held
    intro names
    induction held generalizing fresh with
    | nil =>
      simp only [holdAll]
      exact finishExit places
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact reach_withAtom S hs fun v hv =>
        .write (S.own (at_.here x (names (x, a) List.mem_cons_self))) hv
          (ih fun e he => names e (List.mem_cons_of_mem _ he))

private theorem partMove_prod {scope : List (String × String)} {s : Tree} {m : PartMove}
    (e : partMove? scope s = some m) : m.stmt.prod = s.prod := by
  unfold partMove? at e
  split at e
  · cases e
  · cases e
    rfl

/-- The bindings a statement that moves a part ends are in its scope. -/
private theorem partMove_ended {scope : List (String × String)} {s : Tree} {m : PartMove} (hs : ScopeOf N scope)
    (e : partMove? scope s = some m) : NamesOf N m.ended := by
  have names : NamesOf N (endedOwners scope s) := by
    intro x hx
    unfold endedOwners at hx
    obtain ⟨y, _, found⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hx)
    exact hs.lookup found
  unfold partMove? at e
  generalize endedOwners scope s = ended at e names
  cases ended with
  | nil => cases e
  | cons owner owners =>
    have e := Option.some.inj e
    subst e
    exact names

private theorem heldScope {pos : SPos} (at_ : PointNames N f pos) (m : PartMove) {scope : List (String × String)}
    (names : ∀ a ∈ m.held, SourceNames.HoldName a.1) (hs : ScopeOf N scope) : ScopeOf N (m.names pos ++ scope) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact at_.here a.1 (names a ha)
  · exact hs e he

set_option maxHeartbeats 1000000 in
private theorem listRow_reach (S : Names T act N) (rd : ReleasesNamed prm) {pt : SourcePt} {pi : PosInfo}
    {es : List Tree} {i : Nat} {second : Bool} (at_ : PointNames N f pt.pos) (plain : ScopeOf OpenName pi.scope)
    (clean : ∀ x ∈ es, x.Clean) (hs : ScopeOf N pi.scope) :
    RowReach T Got true (listRow mk prm src pt act pi es i second) := by
  have slot : T (listSlot act i) := S.own (S.slot i)
  unfold listRow
  split
  · exact .outside _
  · rename_i e found
    cases moves : partMove? pi.scope (.node "return_stmt" [e]) with
    | none =>
      dsimp only
      repeat' first
        | exact .outside _
        | with_reducible exact reach_callRow S hs (oneDest slot)
        | with_reducible exact reach_targetRow S hs slot
        | exact reach_apply (by assumption) slot
        | exact .write slot (by assumption) (finishQuiet rfl rfl rfl trivial trivial)
        | (refine reach_withAtom S hs ?_; intro _ _)
        | (refine reach_withExpr S hs ?_; intro _ _ _)
        | split
    | some m =>
      have named := (SourceNames.partMove_plain plain.plain (SourceNames.single (clean e (List.mem_of_getElem? found))) moves).2.1
      have inner := heldScope at_ m named hs
      dsimp only
      repeat' first
        | exact .outside _
        | with_reducible exact reach_callRow S inner (oneDest slot)
        | with_reducible exact reach_targetRow S inner slot
        | exact holdRow_reach S rd at_ hs named (partMove_ended hs moves) _
        | exact reach_apply (by assumption) slot
        | exact .write slot (by assumption) (finishQuiet rfl rfl rfl trivial trivial)
        | (refine reach_withAtom S inner ?_; intro _ _)
        | (refine reach_withExpr S inner ?_; intro _ _ _)
        | split

/-- Each row at a point of the source names only places that lead from the
names at that point. -/
theorem sourceRow_reach (S : Names T act N) (rd : ReleasesNamed prm) (fns : SourceNames.Fns src) (pt : SourcePt)
    (at_ : ∀ f pi, src.fn? pt.fn = some f → posInfo f pt.pos = some pi → PointNames N f pt.pos) :
    RowReach T Got true (sourceRowWith mk prm src posInfo pt act) := by
  cases caller : pt.caller with
  | some a =>
    simp only [sourceRowWith, caller]
    exact .outside _
  | none =>
    cases fn : src.fn? pt.fn with
    | none =>
      simp only [sourceRowWith, caller, fn]
      exact .outside _
    | some f =>
      cases info : posInfo f pt.pos with
      | none =>
        simp only [sourceRowWith, caller, fn, info]
        exact .outside _
      | some pi =>
        have names := at_ f pi fn info
        have hs := names.scope pi info
        have tidy := SourceNames.posInfo_plain (SourceNames.fnOf fns fn) info
        cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
        | some listed =>
          obtain ⟨es, i, second⟩ := listed
          simp only [sourceRowWith, caller, fn, info, stage]
          exact listRow_reach S rd names tidy.scope (SourceCopies.listStage_clean tidy.stmt stage) hs
        | none =>
        cases moves : partMove? pi.scope pi.stmt with
        | none =>
          simp only [sourceRowWith, caller, fn, info, stage, moves]
          exact stmtRow_reach S rd names tidy.stmt hs (names.init pi info)
        | some m =>
          obtain ⟨moved, held, _, _⟩ := SourceNames.partMove_plain tidy.scope.plain tidy.stmt moves
          by_cases start : pt.phase = 0
          · simp only [sourceRowWith, caller, fn, info, stage, moves, ite_eq_left start]
            exact holdRow_reach S rd names hs held (partMove_ended hs moves) _
          · have row := stmtRow_reach (Got := Got) (mk := mk) (src := src) S rd
              (pt := { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase })
              (pi := { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope }) names moved
              (heldScope names m held hs) (fun kind => names.init pi info ((partMove_prod moves).symm.trans kind))
            simp only [sourceRowWith, caller, fn, info, stage, moves, ite_eq_right start]
            simpa only [caller] using row

end Rows

end Kernel.RowReaches
