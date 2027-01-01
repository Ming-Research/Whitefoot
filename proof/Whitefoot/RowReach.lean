module

public import Whitefoot.SourceCopies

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
those names moved to other activations, which `T` accounts for.
-/

@[expose] public section


namespace Kernel.RowReaches

variable {P : Type}

/-- Every place a value names is of `T`. -/
def Within (T : Place → Prop) (h : Held) : Prop := ∀ p ∈ h.places, T p

/-- The handles a control uses are those of `Got`. -/
def Picks (Got : ObjId → Prop) : Control P → Prop
  | .share o _ _ => Got o
  | .atomicBegin o h _ => ∀ i ∈ h.held o, Got i
  | _ => True

/-- What a control names and passes on lies in `T`, it leaves no word for a
guard, and the handles it uses are of `Got`. -/
structure ControlReach (T : Place → Prop) (Got : ObjId → Prop) (c : Control P) : Prop where
  places : ∀ p ∈ c.places, T p
  passes : ∀ v ∈ c.passes, Within T v
  words : c.guardWords = []
  picks : Picks Got c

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

/-- The places a row of activation `act` may start from: a binding under each
name of `N`, and the state of an object. The set goes on below each place. -/
structure Names (T : Place → Prop) (act : ActId) (N : String → Prop) : Prop where
  under : ∀ {p : Place} (s : Path), T p → T ⟨p.root, p.path ++ s⟩
  state : ∀ o, T ⟨.state o, []⟩
  own : ∀ {x : String}, N x → T (Place.binding act x)
  hidden : ∀ (x : String) (pos : SPos), N (hiddenName x pos)
  slot : ∀ i : Nat, N s!"#list{i}"
  displaced : N displacedName

/-- The names in scope at a position of a function, those its statement binds,
and the one its value is delivered to. -/
structure PointNames (N : String → Prop) (f : SourceFn) (pos : SPos) : Prop where
  scope : ∀ pi, posInfo f pos = some pi → ScopeOf N pi.scope
  point : ∀ phase, NamesOf N (pointScopeBy posInfo f pos phase)
  here : ∀ x, N (binderName x pos)
  block : ∀ x k, N (binderName x (pos ++ [k]))
  init : ∀ q x, enclosingInit f.body pos = some (q, x) → N (binderName x q)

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
  .finish ⟨hd, argValues h, rfl, trivial⟩

private theorem finishStart {e r : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} (h : ArgsWithin T args) (hd : ∀ p, dest = some p → T p) :
    RowReach T Got fresh (.finish (.start e args dest r walk)) :=
  .finish ⟨fun p hp => hd p (Option.mem_toList.mp hp), argValues h, rfl, trivial⟩

private theorem noDest : ∀ p, (none : Option Place) = some p → T p := fun _ no => by cases no

private theorem someDest {q : Place} (h : T q) : ∀ p, some q = some p → T p := fun _ e => by
  cases e
  exact h

private theorem finishExit {ends : List String} {rel : List (Place × (Owned → List ObjId))} {next : P}
    (hr : ∀ e ∈ rel, T e.1) : RowReach T Got fresh (.finish (.scopeExit ends rel next)) := by
  refine .finish ⟨fun p hp => ?_, noValues, rfl, trivial⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact hr e he

private theorem oneDest {q : Place} (h : T q) : ∀ p ∈ [q], T p := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact h

private theorem finishCreate {kind : ObjKind} {walk : Owned → List ObjId} {v : Owned} {dest : Place} {next : P}
    (h : T dest) : RowReach T Got fresh (.finish (.create kind walk v dest next)) :=
  .finish ⟨oneDest h, noValues, rfl, trivial⟩

private theorem finishShare {o : ObjId} {dest : Place} {next : P} (h : T dest) (got : Got o) :
    RowReach T Got fresh (.finish (.share o dest next)) :=
  .finish ⟨oneDest h, noValues, rfl, got⟩

private theorem finishJoinOne {dest : Place} {next : P} (h : T dest) :
    RowReach T Got fresh (.finish (.joinOne dest next)) :=
  .finish ⟨oneDest h, noValues, rfl, trivial⟩

private theorem finishRet {vs : List Owned} : RowReach (P := P) T Got fresh (.finish (.ret vs)) := by
  refine .finish ⟨fun _ no => (by cases no), fun v hv => ?_, rfl, trivial⟩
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
    (at_ : os[k]? = some o) (words : h.words = []) (beside : h.beside = os.eraseIdx k) :
    RowReach T Got fresh (.finish (.atomicBegin o h next)) := by
  refine .finish ⟨fun _ no => (by cases no), noValues, words, fun i hi => ?_⟩
  rcases List.mem_cons.mp hi with rfl | hi
  · exact got _ (List.mem_of_getElem? at_)
  · have mem := fresh_mem hi
    rw [beside] at mem
    exact got i (List.mem_of_mem_eraseIdx mem)

private theorem finishTail {e : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (h : ArgsWithin T args) (hr : ∀ e ∈ rel, T e.1) : RowReach T Got fresh (.finish (.tail e args rel)) := by
  refine .finish ⟨fun p hp => ?_, argValues h, rfl, trivial⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact hr e he

private theorem finishHost {fn : HostFn} {vs : List Owned} {waits : Bool} {dest : Place} {writes : List Place}
    {next : P} (hd : T dest) (hw : ∀ p ∈ writes, T p) :
    RowReach T Got fresh (.finish (.host fn vs waits dest writes next)) := by
  refine .finish ⟨fun p hp => ?_, noValues, rfl, trivial⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hd
  · exact hw p hp

private theorem finishQuiet {c : Control P} (places : c.places = []) (passes : c.passes = [])
    (words : c.guardWords = []) (picks : Picks Got c) : RowReach T Got fresh (.finish c) :=
  .finish ⟨by rw [places]; exact fun _ no => (by cases no), by rw [passes]; exact noValues, words, picks⟩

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

private theorem slots_within (S : Names T act N) {q : Place} {ks : List Place} (h : Within T (.ref q ks))
    (sub : Subscript) (hd cap : Nat) (offs : List Nat) :
    Within T (.range q.run (slotPlaces sub q hd cap offs) ks) := by
  intro p hp
  rcases range_places.mp hp with hp | rfl | hp
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    exact S.under (p := q) _ (ref_target h)
  · exact ref_target h
  · exact keys_within h p hp

private theorem reach_run (cl : WalkReach T G) (S : Names T act N) {sub? : Option Subscript} {base lo hi : Held}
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

private theorem reach_entries (cl : WalkReach T G) (S : Names T act N) {k : Place → List Place → Row P}
    (hk : ∀ q ks, T q → (∀ p ∈ ks, T p) → G (k q ks)) {h : Held} (hh : Within T h) :
    G (withEntriesLength k h) := by
  cases h with
  | owned v => exact cl.outside _
  | ref q ks => exact cl.outside _
  | range b es ks =>
    obtain ⟨m, keyed⟩ := b
    cases keyed with
    | false => exact cl.outside _
    | true =>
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

private theorem reach_mapEntries (cl : WalkReach T G) (S : Names T act N) {p q : KeyedPlace} {k : Held → Row P}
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

private theorem reach_operands (cl : WalkReach T G) (S : Names T act N) (prm : RowParams) (src : Source)
    {scope : List (String × String)} (hs : ScopeOf N scope) (fuel : Nat) :
    (∀ n (k : Held → Row P), (∀ h : Held, Within T h → G (k h)) →
      G (withAtom prm src act scope fuel n k)) ∧
    (∀ n (k : KeyedPlace → Row P), (∀ q : KeyedPlace, Within T q.borrowed → G (k q)) →
      G (withPlace prm src act scope fuel n k)) ∧
    (∀ (p : KeyedPlace) ss (k : KeyedPlace → Row P), Within T p.borrowed →
      (∀ q : KeyedPlace, Within T q.borrowed → G (k q)) →
      G (withSteps prm src act scope fuel p ss k)) ∧
    (∀ r (k : Held → Row P), (∀ h : Held, Within T h → G (k h)) →
      G (withRunOf prm src act scope fuel r k)) ∧
    (∀ (h : Held) s ss (k : KeyedPlace → Row P), Within T h → (∀ q : KeyedPlace, Within T q.borrowed → G (k q)) →
      G (withRangeStep prm src act scope fuel h s ss k)) ∧
    (∀ (h : Held) ss (k : KeyedPlace → Row P), Within T h → (∀ q : KeyedPlace, Within T q.borrowed → G (k q)) →
      G (withElement prm src act scope fuel h ss k)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;> exact cl.outside _
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k hk
      rw [withAtom]
      split
      · split
        · exact hk _ (owned_within _)
        · exact cl.outside _
      · exact place _ _ fun q hq => cl.consume (ref_target hq) hk
      · rename_i p _
        cases runBorrow? p with
        | none =>
          dsimp only
          cases entriesBorrow? (prm.key src) p with
          | some ends => exact place _ _ fun q hq => place _ _ fun s hs => reach_mapEntries cl S hq hs hk
          | none =>
            dsimp only
            split
            · split
              · exact place _ _ fun q hq => cl.read (ref_target hq) fun h hh =>
                  reach_entries cl S (fun _ _ hm hks => hk _ (ref_within hm hks)) hh
              · exact cl.outside _
            · split
              · rename_i d _
                refine place _ _ fun q hq => ?_
                have next (i : Held) : G (withDescriptor d q i k) := by
                  unfold withDescriptor
                  repeat' first
                    | exact cl.outside _
                    | exact reach_run cl S hq hk
                    | (refine cl.read (S.under (p := q.place) _ (ref_target hq)) ?_; intro _ _)
                    | split
                split
                · exact atom _ _ fun i _ => next i
                · exact next _
              · exact place _ _ fun q hq => hk _ hq
        | some r => exact runOf _ _ hk
      · repeat' first
          | exact cl.outside _
          | exact place _ _ fun q hq => cl.read (ref_target hq) hk
          | exact place _ _ fun q hq => cl.read (S.under (p := q.place) _ (ref_target hq)) hk
          | exact place _ _ fun q hq => cl.read (ref_target hq) fun h _ => reach_count cl hk h
          | exact place _ _ fun q hq => cl.read (ref_target hq) fun h hh =>
              reach_entries cl S (fun _ _ hm _ => cl.read hm hk) hh
          | exact place _ _ fun _ _ => hk _ (owned_within _)
          | exact runOf _ _ fun h _ => reach_count cl hk h
          | split
      · exact cl.outside _
    · intro n k hk
      rw [withPlace]
      split
      · split
        · exact steps _ _ _ (ref_within (S.own (hs.lookup (by assumption))) fun _ no => (by cases no)) hk
        · exact cl.outside _
      · exact cl.outside _
    · intro p ss k hp hk
      cases ss with
      | nil =>
        rw [withSteps]
        exact hk p hp
      | cons s rest =>
        simp only [withSteps, withSlot]
        repeat' first
          | exact cl.outside _
          | exact steps _ _ _ (ref_within (S.under (p := p.place) _ (ref_target hp)) (keys_within hp)) hk
          | exact steps _ _ _
              (ref_within (deref_within (by assumption) (by assumption)) (keys_within (by assumption))) hk
          | exact range _ _ _ _ (by assumption) hk
          | exact element _ _ _ (by assumption) hk
          | (refine cl.read (S.under (p := p.place) _ (ref_target hp)) ?_; intro h hh)
          | (refine cl.read (ref_target hp) ?_; intro h hh)
          | (refine reach_keyBytes cl
              (fun q hq => (by assumption : Within T _) q (range_places.mpr (.inl hq))) ?_; intro _)
          | (apply atom; intro _ _)
          | split
    · intro r k hk
      rw [withRunOf]
      exact place _ _ fun q hq => reach_runBase cl hq fun base hb =>
        atom _ _ fun lo _ => atom _ _ fun hi _ => reach_run cl S hb hk
    · intro h s ss k hh hk
      rw [withRangeStep]
      split
      · exact atom _ _ fun lo _ => atom _ _ fun hi _ => reach_run cl S hh fun run hr => element _ _ _ hr hk
      · exact cl.outside _
    · intro h ss k hh hk
      cases ss with
      | nil =>
        rw [withElement]
        exact cl.outside _
      | cons s rest =>
        rw [withElement]
        repeat' first
          | exact cl.outside _
          | exact steps _ _ _ (ref_within (deref_within (by assumption) hh) (keys_within hh)) hk
          | (apply atom; intro _ _)
          | split

variable {prm : RowParams} {src : Source} {scope : List (String × String)} {fuel : Nat} {fresh : Bool}

theorem reach_withAtom (S : Names T act N) (hs : ScopeOf N scope) {n : Tree} {k : Held → Row P}
    (hk : ∀ h : Held, Within T h → RowReach T Got fresh (k h)) :
    RowReach T Got fresh (withAtom prm src act scope fuel n k) :=
  (reach_operands reach_closed S prm src hs fuel).1 n k hk

theorem reach_withPlace (S : Names T act N) (hs : ScopeOf N scope) {n : Tree} {k : KeyedPlace → Row P}
    (hk : ∀ q : KeyedPlace, T q.place → Within T q.borrowed → RowReach T Got fresh (k q)) :
    RowReach T Got fresh (withPlace prm src act scope fuel n k) :=
  (reach_operands reach_closed S prm src hs fuel).2.1 n k fun q hq => hk q (ref_target hq) hq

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

theorem reach_withAtoms (S : Names T act N) (hs : ScopeOf N scope) {ns : List Tree} {k : List Held → Row P}
    (hk : ∀ vs : List Held, (∀ v ∈ vs, Within T v) → RowReach T Got fresh (k vs)) :
    RowReach T Got fresh (withAtoms prm src act scope fuel ns k) := by
  induction ns generalizing k with
  | nil =>
    rw [withAtoms]
    exact hk [] noValues
  | cons n ns ih =>
    rw [withAtoms]
    exact reach_withAtom S hs fun v hv => ih fun vs hvs => hk (v :: vs) (consValues hv hvs)

theorem reach_withArgs (S : Names T act N) (hs : ScopeOf N scope) {as : List (String × Tree)}
    {k : List (String × Held) → Row P} (hk : ∀ args, ArgsWithin T args → RowReach T Got fresh (k args)) :
    RowReach T Got fresh (withArgs prm src act scope fuel as k) := by
  unfold withArgs
  refine reach_withAtoms S hs fun vs hvs => hk _ fun a ha => ?_
  obtain ⟨x, v⟩ := a
  exact hvs v (List.of_mem_zip ha).2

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
        | exact finishQuiet rfl rfl rfl trivial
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

theorem reach_callRow (S : Names T act N) (hs : ScopeOf N scope) {g : SourceFn} {as : List (String × Tree)}
    {dests : List Place} {resume : Option P} (hd : ∀ p ∈ dests, T p) :
    RowReach T Got fresh (callRow mk prm src act scope fuel g as dests resume) := by
  unfold callRow
  refine reach_withArgs S hs fun args ha => ?_
  cases resume with
  | none => exact .outside _
  | some r => exact finishCall (boundArgs_within ha) hd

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
             · exact at_.init _ _ (by assumption)
             · exact here b (List.mem_of_mem_drop hb))

private theorem same {rel left : List (Place × (Owned → List ObjId))} (h : ∀ e ∈ rel, T e.1) (e : rel = left) :
    ∀ e ∈ left, T e.1 := e ▸ h

private theorem noDests : ∀ p ∈ ([] : List Place), T p := fun _ mem => by cases mem

private theorem reach_edge (S : Names T act N) (rd : ReleasesNamed prm) {fromPos : SPos} (at_ : PointNames N f fromPos)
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
    · exact finishQuiet rfl rfl rfl trivial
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

private theorem listBindings (S : Names T act N) {pos : SPos} (at_ : PointNames N f pos) {s : Tree} :
    ∀ p ∈ (bindsAfter s).map fun x => Place.binding act (binderName x pos), T p := by
  intro p hp
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
  exact S.own (at_.here x)

private theorem nowhere : ∀ q, (none : Option KeyedPlace) = some q → Within T q.borrowed := fun _ e => by cases e

private theorem selected {p : KeyedPlace} (h : Within T p.borrowed) :
    ∀ q, some p = some q → Within T q.borrowed := fun _ e => by
  cases e
  exact h

/-- The bindings an arm writes. -/
private theorem armWrites (S : Names T act N) {pos : SPos} (at_ : PointNames N f pos) {arms : List Tree} {k : Nat}
    {v : Owned} {through : Option KeyedPlace} (ht : ∀ q, through = some q → Within T q.borrowed) :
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
  intro w hw
  split at hw
  · split at hw
    · obtain ⟨⟨fld, b⟩, _, e⟩ := List.mem_filterMap.mp hw
      obtain ⟨i, _, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨pv, _, rfl⟩ := Option.map_eq_some_iff.mp e
      refine ⟨S.own (at_.block b k), ?_⟩
      cases through with
      | none => exact owned_within pv
      | some q =>
        exact ref_within (S.under (p := q.place) _ (ref_target (ht q rfl))) (keys_within (ht q rfl))
    · cases hw
  · cases hw

/-- The bindings a destructuring writes. -/
private theorem partWrites (S : Names T act N) {pos : SPos} (at_ : PointNames N f pos) {fbs : List (String × String)}
    {v : Owned} {fields : List String} :
    ∀ w ∈ fbs.filterMap fun (fld, b) =>
          (fields.findIdx? (· == fld)).bind fun i =>
            ((partsOf v)[i]?.bind id).map fun pv => (Place.binding act (binderName b pos), Held.owned pv),
      T w.1 ∧ Within T w.2 := by
  intro w hw
  obtain ⟨⟨fld, b⟩, _, e⟩ := List.mem_filterMap.mp hw
  obtain ⟨i, _, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨pv, _, rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨S.own (at_.here b), owned_within pv⟩

/-- What an atomic statement writes: a reference to a state in each of its
bindings. -/
private theorem stateWrites (S : Names T act N) {pos : SPos} (at_ : PointNames N f pos)
    {targets : List (String × Tree)} {os : List ObjId} :
    ∀ w ∈ (targets.zip os).map fun t =>
        (Place.binding act (binderName t.1.1 (pos ++ [0])), Held.ref ⟨.state t.2, []⟩), T w.1 ∧ Within T w.2 := by
  intro w hw
  obtain ⟨⟨t, o⟩, _, rfl⟩ := List.mem_map.mp hw
  exact ⟨S.own (at_.block _ 0), ref_within (S.state o) fun _ no => (by cases no)⟩

/-- Close that a place a statement's row names is of `T`. -/
local macro "place_reach" S:term:max at_:term:max : tactic => `(tactic|
  first
    | with_reducible assumption
    | with_reducible exact Names.own $S (Names.hidden $S _ _)
    | with_reducible exact Names.own $S (Names.displaced $S)
    | with_reducible exact Names.own $S (PointNames.here $at_ _)
    | with_reducible exact Names.own $S (PointNames.block $at_ _ _)
    | with_reducible exact Names.own $S (PointNames.init $at_ _ _ (by assumption))
    | exact Names.own $S (Names.hidden $S _ _)
    | exact Names.own $S (PointNames.here $at_ _)
    | exact Names.own $S (PointNames.block $at_ _ _)
    | exact Names.own $S (PointNames.init $at_ _ _ (by assumption))
    | assumption)

/-- Close that a value a statement's row writes names places of `T`. -/
local macro "value_reach" : tactic => `(tactic|
  first
    | with_reducible assumption
    | exact owned_within _
    | assumption)

set_option maxHeartbeats 16000000 in
private theorem stmtRow_reach (S : Names T act N) (rd : ReleasesNamed prm) {pt : SourcePt} {pi : PosInfo}
    (at_ : PointNames N f pt.pos) (hs : ScopeOf N pi.scope) :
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
         | exact finishQuiet rfl rfl rfl trivial
         | exact finishJoinOne (by place_reach S at_)
         | exact finishStart (by assumption) noDest
         | exact finishStart (by assumption) (someDest (by place_reach S at_))
         | exact finishExit (oneRelease (by place_reach S at_))
         | exact finishExit (released S rd (return_names S at_))
         | exact finishBegin (by assumption) (by assumption) rfl rfl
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
           | exact oneRelease (by place_reach S at_))
    | (with_reducible refine reach_callRow S hs ?_
       first
         | with_reducible exact noDests
         | exact hiddens S
         | exact listBindings S at_
         | exact oneDest (by place_reach S at_))
    | with_reducible exact reach_updateRow S hs
    | with_reducible exact reach_tailRow S rd hs at_
    | (with_reducible refine reach_targetRow S hs ?_
       place_reach S at_)
    | (with_reducible refine reach_startTargetRow S hs ?_
       first
         | exact noDest
         | exact someDest (by place_reach S at_))
    | with_reducible exact reach_targetUpdateRow S hs
    | (with_reducible refine reach_apply ?_ ?_
       · assumption
       · place_reach S at_)
    | (with_reducible refine reach_propagate ?_ ?_ _ <;> intros)
    | (with_reducible refine reach_writeAll ?_ ?_
       · first
           | with_reducible exact keptWrites S (by assumption)
           | with_reducible exact keptWrites S (consValues (by value_reach) noValues)
           | exact armWrites S at_ (through := none) nowhere
           | exact armWrites S at_ (through := some _) (selected (by assumption))
           | exact stateWrites S at_
           | exact partWrites S at_
           | exact packedWrites (listBindings S at_)
       intro _)
    | (with_reducible refine .write ?_ ?_ ?_
       · place_reach S at_
       · value_reach)
    | (with_reducible refine reach_takeHeld ?_ ?_
       · first
           | exact keptTaken S
           | exact listTaken S
       intro _ _)
    | (with_reducible refine reach_takeOne ?_ ?_
       · place_reach S at_
       intro _ _)
    | (with_reducible refine .consume ?_ ?_
       · place_reach S at_
       intro _ _)
    | (with_reducible refine .read ?_ ?_
       · place_reach S at_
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
    (at_ : PointNames N f pt.pos) (hs : ScopeOf N pi.scope) (ended : NamesOf N m.ended) (second : Nat) :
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
    generalize m.held = held
    induction held generalizing fresh with
    | nil =>
      simp only [holdAll]
      exact finishExit places
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact reach_withAtom S hs fun v hv => .write (S.own (at_.here x)) hv ih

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
    (hs : ScopeOf N scope) : ScopeOf N (m.names pos ++ scope) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact at_.here a.1
  · exact hs e he

set_option maxHeartbeats 1000000 in
private theorem listRow_reach (S : Names T act N) (rd : ReleasesNamed prm) {pt : SourcePt} {pi : PosInfo}
    {es : List Tree} {i : Nat} {second : Bool} (at_ : PointNames N f pt.pos) (hs : ScopeOf N pi.scope) :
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
        | exact .write slot (by assumption) (finishQuiet rfl rfl rfl trivial)
        | (refine reach_withAtom S hs ?_; intro _ _)
        | (refine reach_withExpr S hs ?_; intro _ _ _)
        | split
    | some m =>
      have inner := heldScope at_ m hs
      dsimp only
      repeat' first
        | exact .outside _
        | with_reducible exact reach_callRow S inner (oneDest slot)
        | with_reducible exact reach_targetRow S inner slot
        | exact holdRow_reach S rd at_ hs (partMove_ended hs moves) _
        | exact reach_apply (by assumption) slot
        | exact .write slot (by assumption) (finishQuiet rfl rfl rfl trivial)
        | (refine reach_withAtom S inner ?_; intro _ _)
        | (refine reach_withExpr S inner ?_; intro _ _ _)
        | split

/-- Each row at a point of the source names only places that lead from the
names at that point. -/
theorem sourceRow_reach (S : Names T act N) (rd : ReleasesNamed prm) (pt : SourcePt)
    (at_ : ∀ f, src.fn? pt.fn = some f → PointNames N f pt.pos) :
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
      have names := at_ f fn
      cases info : posInfo f pt.pos with
      | none =>
        simp only [sourceRowWith, caller, fn, info]
        exact .outside _
      | some pi =>
        have hs := names.scope pi info
        cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
        | some listed =>
          obtain ⟨es, i, second⟩ := listed
          simp only [sourceRowWith, caller, fn, info, stage]
          exact listRow_reach S rd names hs
        | none =>
        cases moves : partMove? pi.scope pi.stmt with
        | none =>
          simp only [sourceRowWith, caller, fn, info, stage, moves]
          exact stmtRow_reach S rd names hs
        | some m =>
          by_cases start : pt.phase = 0
          · simp only [sourceRowWith, caller, fn, info, stage, moves, ite_eq_left start]
            exact holdRow_reach S rd names hs (partMove_ended hs moves) _
          · have row := stmtRow_reach (Got := Got) (mk := mk) (src := src) S rd
              (pt := { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase })
              (pi := { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope }) names
              (heldScope names m hs)
            simp only [sourceRowWith, caller, fn, info, stage, moves, ite_eq_right start]
            simpa only [caller] using row

end Rows

end Kernel.RowReaches
