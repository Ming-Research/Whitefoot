import Whitefoot.OwnProofs.EventAccesses

/-!
# The events that write whole bindings only (part L4)

An event that is no assignment, update, exchange or end take resolves its
places, reads or consumes them, and writes nothing but whole bindings. So a
row cut inside it goes on (`binding_event`, with `Tries.handles`). The lemmas
before it take an event's accesses apart one group at a time: a run of
operands (`args_split`, `leaves_split`), the reads of a place's resolution
(`resolve_split`), and an access of the place itself after them
(`take_split`). Each says that the access attempted is in the group, where
`Handles` gives what is to be shown of it, or that it comes after the group.
-/

namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
variable {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)} {sa : SAccess Ty}
  {acc : Access} {value : Option Held}

/-- A write of a whole binding. -/
def Whole (s : SAccess Ty) : Prop := s.kind = .write ∧ ∃ x, s.locs = [bindingLoc x]

omit [DecidableEq Ty] in
theorem whole_one (x : String) : ∀ s ∈ [(⟨.write, [bindingLoc x], false, none, none⟩ : SAccess Ty)], Whole s := by
  intro s hs
  rw [List.mem_singleton.mp hs]
  exact ⟨rfl, x, rfl⟩

omit [DecidableEq Ty] in
theorem whole_map {α : Type} (g : α → String) (xs : List α) :
    ∀ s ∈ xs.map (fun x => (⟨.write, [bindingLoc (g x)], false, none, none⟩ : SAccess Ty)), Whole s := by
  intro s hs
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
  exact ⟨rfl, g x, rfl⟩

omit [DecidableEq Ty] in
theorem whole_append {xs ys : List (SAccess Ty)} (hx : ∀ s ∈ xs, Whole s) (hy : ∀ s ∈ ys, Whole s) :
    ∀ s ∈ xs ++ ys, Whole s :=
  fun s hs => (List.mem_append.mp hs).elim (hx s) (hy s)

omit [DecidableEq Ty] in
theorem whole_if {q : Prop} [Decidable q] {xs : List (SAccess Ty)} (hx : ∀ s ∈ xs, Whole s) :
    ∀ s ∈ (if q then xs else []), Whole s := by
  split
  · exact hx
  · simp

/-- An access of a cell's word goes on where the store is the one the row
starts in: the word is there for as long as a handle of the cell is
(`WordsThere`). -/
theorem word_goes {kind : AccessKind} {h : RPlace Ty} {claim : Bool}
    (T : Tries d acc value ⟨kind, [], false, none, some (.word h claim)⟩)
    (roots : ∀ R, d.store.root? R = d.m.store.root? R) : GoesOn d acc := by
  obtain ⟨_, _, kind_⟩ := matched_word T.matched rfl
  have held := T.held
  simp only [accessHeld, Option.all_some, wordHeld] at held
  split at held
  rotate_left
  · cases held
  rename_i q _
  split at held
  rotate_left
  · cases held
  rename_i o get
  obtain ⟨place, typed⟩ := Bool.and_eq_true_iff.mp held
  have place := eq_of_beq place
  obtain ⟨t, address, names⟩ := any_witness typed
  have types : d.R.rootTy d.st.frames d.store = d.R.rootTy d.st.frames d.m.store := by
    funext r
    cases r <;> simp only [Realized.rootTy, stackRootTy, roots]
  rw [types, RowTail.addressTy_congr (roots q.root) rfl] at address
  rw [RowTail.get_congr (roots q.root)] at get
  have there := d.reached.known.words d.running.2.1 d.st (List.mem_of_find?_eq_some d.running.2.2.1) q o t get address
    names
  rw [← roots] at there
  obtain ⟨v, here⟩ := Option.isSome_iff_exists.mp there
  have found : d.store.get? acc.place = some v := by
    rw [place]
    exact here
  have exist : d.store.placeExists acc.place = true := by
    rw [place]
    simp [Store.placeExists, Store.rootExists]
  have starts := T.starts
  show ∃ added next t, RowAdvance d.st.reach d.row d.store acc added next t
  generalize d.row = row at starts ⊢
  cases row with
  | read p k =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    have root : (p.redirectBy d.st.reach.redirect).root = .word o := congrArg Place.root place
    exact ⟨_, _, _, .read rfl (by simp [Access.defined, exist, Store.holds, found, Access.admitted, root]) found⟩
  | consume p k mark =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    simp at kind_
  | write p w next =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    simp at kind_
  | claim p u k =>
    simp only [Row.attempt, Attempt.access.injEq] at starts
    obtain ⟨rfl, _⟩ := starts
    have root : (p.redirectBy d.st.reach.redirect).root = .word o := congrArg Place.root place
    have defined : ({ kind := .write, place := p.redirectBy d.st.reach.redirect, claim := true } : Access).defined d.store
        d.st.reach.writeHolding = true := by
      simp [Access.defined, exist, Access.admitted, root]
    cases new : u v with
    | none => exact ⟨_, _, _, .claim rfl defined found new rfl⟩
    | some w =>
      have put : d.store.put
          ({ kind := .write, place := p.redirectBy d.st.reach.redirect, claim := true } : Access).place (some w) =
            some (d.store.setRoot (.word o) (some w)) := by
        rw [place]
        exact Store.put_root _ _ _
      exact ⟨_, _, _, .claim rfl defined found new put⟩
  | outside why => cases starts
  | finish c => cases starts

/-- `Q` holds of a cut before the access `sa` of the event, after its accesses
`left`: where `sa` writes a whole binding, where it is an operand's, where it is of a
place judged after reads alone, a read of the place's resolution or the access
of the place itself, and where it is of a cell's word in the store the row
starts in. -/
structure Handles (I : Inside d pre post e) (left : List (SAccess Ty)) (sa : SAccess Ty) (Q : Prop) : Prop where
  writes : Whole sa → Q
  operands : ∀ (xs : List (Arg Ty)) (rest : ReadWidths → Nat → List (SAccess Ty)) (right : List (SAccess Ty)),
    (∀ kw k, evAccesses kw d.context (d.after pre) k e =
      xs.flatMap (RowTail.argAccesses kw d.context (d.after pre)) ++ rest kw k) →
    (RowEditEvents.argsFrom d.context xs (d.after pre) []).2 = [] →
    (∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places) →
    xs.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) = left ++ sa :: right → Q
  resolves : ∀ p, Usable I (d.after pre) [] [] [] p → (∀ s ∈ left, s.kind = .read) →
    sa ∈ resolveAccesses d.widths d.context (d.after pre) p → Q
  takes : ∀ p kind mark, kind ≠ .write → Usable I (d.after pre) [] [] [] p →
    sa = ⟨kind, resolve (d.after pre) p, mark, some p, none⟩ → Q
  words : ∀ kind h claim, sa = ⟨kind, [], false, none, some (.word h claim)⟩ →
    (∀ R, d.store.root? R = d.m.store.root? R) → Q

/-- An access that the row attempts goes on in each of these places. -/
theorem Tries.handles (T : Tries d acc value sa) (I : Inside d pre post e) (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) :
    Handles I left sa (GoesOn d acc) where
  writes := by
    rintro ⟨write, _, locs⟩
    exact bound_goes I T write locs
  operands := fun _ _ _ made clean places inside => operands_go I made clean places eq count inside T
  resolves := fun _ U _ mem => U.resolves mem (by rw [eq]; simp) T (fun _ => by simp) (by simp)
  takes := by
    rintro p kind mark nw U rfl
    exact U.takes nw (by rw [eq]; simp) T (by simp)
  words := by
    rintro kind h claim rfl roots
    exact word_goes T roots

/-- What is left of an event writes whole bindings only. -/
theorem writes_go {I : Inside d pre post e} {Q : Prop} (H : Handles I left sa Q) {tail l : List (SAccess Ty)}
    (rest : tail = l ++ sa :: right) (all : ∀ s ∈ tail, Whole s) : Q :=
  H.writes (all sa (by rw [rest]; simp))

/-- The operands an event passes, and what it does after them. -/
theorem args_split (I : Inside d pre post e) (xs : List (Arg Ty)) (rest : ReadWidths → Nat → List (SAccess Ty))
    (made : ∀ kw k, evAccesses kw d.context (d.after pre) k e =
      xs.flatMap (RowTail.argAccesses kw d.context (d.after pre)) ++ rest kw k)
    (clean : (RowEditEvents.argsFrom d.context xs (d.after pre) []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places)
    (eq : accs d pre e = left ++ sa :: right)
    {Q : Prop} (H : Handles I left sa Q) :
    Q ∨ ∃ l, left = xs.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) ++ l ∧
      rest d.widths pre.length = l ++ sa :: right := by
  have whole := eq
  rw [show accs d pre e = _ from made d.widths pre.length] at whole
  rcases split_append _ _ whole with ⟨r, inside⟩ | after
  · exact .inl (H.operands xs rest r made clean places inside)
  · exact .inr after

/-- The operands of the values an event computes, and what it does after
them. -/
theorem leaves_split (I : Inside d pre post e) (ls : List (Leaf Ty)) (rest : ReadWidths → Nat → List (SAccess Ty))
    (made : ∀ kw k, evAccesses kw d.context (d.after pre) k e =
      ls.flatMap (leafAccesses kw d.context (d.after pre)) ++ rest kw k)
    (clean : (useLeaves d.context (d.after pre) ls).2 = []) (places : ∀ p m, .use p m ∈ ls → p ∈ e.places)
    (eq : accs d pre e = left ++ sa :: right)
    {Q : Prop} (H : Handles I left sa Q) :
    Q ∨ ∃ l, left = ls.flatMap (leafAccesses d.widths d.context (d.after pre)) ++ l ∧
      rest d.widths pre.length = l ++ sa :: right := by
  rw [leaves_accesses]
  refine args_split I (ls.map .own) rest (fun kw k => by rw [← leaves_accesses]; exact made kw k) ?_ ?_ eq H
  · rw [← leaves_args]
    exact clean
  · intro x hx p hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    cases l with
    | lit v => cases hp
    | use q m =>
      obtain rfl := Option.some.inj hp
      exact places _ m hl

/-- The reads of the resolution of a place judged after reads alone, and what
the event does after them. -/
theorem resolve_split (I : Inside d pre post e) {p : RPlace Ty} (ready : FirstEvent.Ready d.context (d.after pre) p)
    (parts : namesPart p = false) (named : Named d.context (d.after pre) p) {l₀ l₁ tail : List (SAccess Ty)}
    (before : left = l₀ ++ l₁) (reads : ∀ s ∈ l₀, s.kind = .read)
    (here : resolveAccesses d.widths d.context (d.after pre) p ++ tail = l₁ ++ sa :: right)
    (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {Q : Prop}
    (H : Handles I left sa Q) :
    Q ∨ ∃ l, l₁ = resolveAccesses d.widths d.context (d.after pre) p ++ l ∧ tail = l ++ sa :: right := by
  rcases split_append _ _ here with ⟨r, inside⟩ | after
  · have quiet : ∀ s ∈ left, s.kind = .read := by
      intro s hs
      rw [before] at hs
      rcases List.mem_append.mp hs with hs | hs
      · exact reads s hs
      · exact resolveAccesses_read (inside ▸ List.mem_append_left _ hs)
    exact .inl (H.resolves p (bare_usable I eq count quiet ready parts named) quiet (by rw [inside]; simp))
  · exact .inr after

/-- The same with the read or the consumption of the place itself. -/
theorem take_split (I : Inside d pre post e) {p : RPlace Ty} (ready : FirstEvent.Ready d.context (d.after pre) p)
    (parts : namesPart p = false) (named : Named d.context (d.after pre) p) {l₀ l₁ tail : List (SAccess Ty)}
    {kind : AccessKind} {mark : Bool} (nw : kind ≠ .write) (before : left = l₀ ++ l₁) (reads : ∀ s ∈ l₀, s.kind = .read)
    (here : resolveAccesses d.widths d.context (d.after pre) p ++
      ⟨kind, resolve (d.after pre) p, mark, some p, none⟩ :: tail = l₁ ++ sa :: right)
    (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {Q : Prop}
    (H : Handles I left sa Q) :
    Q ∨ ∃ l, l₁ = resolveAccesses d.widths d.context (d.after pre) p ++
      ⟨kind, resolve (d.after pre) p, mark, some p, none⟩ :: l ∧ tail = l ++ sa :: right := by
  rcases resolve_split I ready parts named before reads here eq count H with go | ⟨l, rfl, after⟩
  · exact .inl go
  cases l with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at after
    obtain ⟨rfl, _⟩ := after
    have quiet : ∀ s ∈ left, s.kind = .read := by
      intro s hs
      rw [before, List.append_nil] at hs
      rcases List.mem_append.mp hs with hs | hs
      · exact reads s hs
      · exact resolveAccesses_read hs
    exact .inl (H.takes p kind mark nw (bare_usable I eq count quiet ready parts named) rfl)
  | cons x l =>
    simp only [List.cons_append, List.cons.injEq] at after
    obtain ⟨rfl, after⟩ := after
    exact .inr ⟨l, rfl, after⟩

/-- Reads alone leave every root as it was. -/
theorem reads_roots (I : Inside d pre post e) (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (reads : ∀ s ∈ left, s.kind = .read) (R : Root) : d.store.root? R = I.s₁.root? R := by
  have le : (RowEvent.accesses I.acc₁).length ≤ (RowEvent.accesses d.events).length := by
    have : (RowEvent.accesses d.events).length = _ := count
    rw [this, I.count₁]
    exact Nat.le_add_right _ _
  exact roots_since (gone := []) (N := d.made) I.path₁ (fun i s low high at_ nonread =>
    absurd (reads s (I.since eq count low high at_)) nonread) d.path le (Nat.le_refl _) R fun _ h => by cases h

/-- Before the first event of a node the store is the one the row starts in. -/
theorem entry_store (I : Inside d pre post e) (first : pre = []) : I.s₁ = d.m.store := by
  subst first
  have start : (Code.rowAt d.R.code d.f.point d.f.act).storeBefore d.st.reach d.f.point d.m.store 0 = some d.m.store :=
    (RowPrefix.entry (r := d.st.reach) (start := Code.rowAt d.R.code d.f.point d.f.act)
      (initial := d.m.store)).storeBefore (point := d.f.point)
  have here := I.path₁.storeBefore (point := d.f.point)
  have none_ : (RowEvent.accesses I.acc₁).length = 0 := I.count₁
  rw [none_] at here
  exact Option.some.inj (here.symm.trans start)

omit [DecidableEq Ty] in
theorem source_place {ls : List (Leaf Ty)} {p : RPlace Ty} {m : Spell} (mem : .use p m ∈ ls) :
    p ∈ ls.filterMap (fun | .use q _ => some q | .lit _ => none) :=
  List.mem_filterMap.mpr ⟨_, mem, rfl⟩

/-- What `Handles` gives holds at each access of an event that writes whole
bindings only. -/
theorem binding_event (I : Inside d pre post e) (assign : ∀ p s, e ≠ .assign p s)
    (update : ∀ p f xs ws, e ≠ .update p f xs ws) (swap : ∀ p q, e ≠ .swap p q) (pop : ∀ b x, e ≠ .pop b x)
    (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {Q : Prop}
    (H : Handles I left sa Q) : Q := by
  have clean := d.clean I.split
  have named := I.typed.2
  have whole := eq
  have read : ∀ {p : RPlace Ty}, p ∈ e.places → accessRejection d.context (d.after pre) p = none →
      ∀ {tail : List (SAccess Ty)}, resolveAccesses d.widths d.context (d.after pre) p ++
        ⟨.read, resolve (d.after pre) p, false, some p, none⟩ :: tail = left ++ sa :: right →
      (∀ s ∈ tail, Whole s) → Q := by
    intro p mem ok tail here all
    rcases take_split I (FirstEvent.access ok) (no_part ok) (named p mem) (l₀ := []) (by simp) rfl (by simp) here eq
      count H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest all
  have form : ∀ {p : RPlace Ty}, Named d.context (d.after pre) p → FirstEvent.Ready d.context (d.after pre) p →
      namesPart p = false →
      ∀ {tail : List (SAccess Ty)}, resolveAccesses d.widths d.context (d.after pre) p ++ tail = left ++ sa :: right →
      (∀ s ∈ tail, Whole s) → Q := by
    intro p name ready parts tail here all
    rcases resolve_split I ready parts name (l₀ := []) rfl (by simp) here eq count H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest all
  cases e with
  | assign p s => exact absurd rfl (assign p s)
  | update p f xs ws => exact absurd rfl (update p f xs ws)
  | swap p q => exact absurd rfl (swap p q)
  | pop b x => exact absurd rfl (pop b x)
  | init x s =>
    rcases leaves_split I s.leaves (fun _ _ => [⟨.write, [bindingLoc x], false, none, none⟩]) (fun _ _ => rfl) clean
      (fun p m mem => source_place mem) eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (whole_one x)
  | share x s t =>
    rcases leaves_split I s.leaves (fun _ _ => []) (fun _ _ => (List.append_nil _).symm) clean
      (fun p m mem => source_place mem) eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (by simp)
  | close x y => exact writes_go H (l := left) whole (whole_one x)
  | start f args x =>
    rcases leaves_split I args (fun _ _ => []) (fun _ _ => (List.append_nil _).symm) clean
      (fun p m mem => source_place mem) eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (by simp)
  | ret s r =>
    cases s with
    | none => exact absurd whole (by simp [accs, evAccesses])
    | some s =>
      have ok : (useLeaves d.context (d.after pre) s.leaves).2 = [] := by
        cases r with
        | none => exact clean
        | some r => simp [evStep] at clean
      rcases leaves_split I s.leaves (fun _ _ => []) (fun _ _ => (List.append_nil _).symm) ok
        (fun p m mem => List.mem_append_left _ (source_place mem)) eq H with go | ⟨l, _, rest⟩
      · exact go
      · exact writes_go H rest (by simp)
  | select l v bs cov =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    rcases leaves_split I [l] (fun _ k => bs.map (fun (x, _) => ⟨.write, [bindingLoc x], false, none, none⟩) ++
      (if l.consumes then cov.map fun i => ⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ else []))
      (fun _ _ => by simp only [evAccesses, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc])
      (by simpa [useLeaves] using clean.1)
      (fun p m mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact List.mem_singleton_self _) eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (whole_append (whole_map (fun x => x.1) bs) (whole_if (whole_map (coverName _) cov)))
  | destructure l bs cov =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    rcases leaves_split I [l] (fun _ k => bs.map (fun (x, _) => ⟨.write, [bindingLoc x], false, none, none⟩) ++
      (if l.consumes then cov.map fun i => ⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ else []))
      (fun _ _ => by simp only [evAccesses, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc])
      (by simpa [useLeaves] using clean.1)
      (fun p m mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact List.mem_singleton_self _) eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (whole_append (whole_map (fun x => x.1) bs) (whole_if (whole_map (coverName _) cov)))
  | call f args ws x tail =>
    have ok : (RowEditEvents.argsFrom d.context args (d.after pre) []).2 = [] := by
      simp only [evStep, callStep] at clean
      cases x <;> exact (List.append_eq_nil_iff.mp clean).1
    rcases args_split I args (fun _ _ => if tail then (List.range args.length).map fun i =>
        ⟨.write, [bindingLoc (tempName "arg" i)], false, none, none⟩ else [])
      (fun _ _ => rfl) ok
      (fun y hy p hp => List.mem_append_right _ (List.mem_filterMap.mpr ⟨y, hy, by
        cases y with
        | ref q => exact hp
        | own l =>
          cases l with
          | lit v => cases hp
          | use q m => exact hp⟩)) eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (whole_if (whole_map (tempName "arg") _))
  | read p =>
    have ok : accessRejection d.context (d.after pre) p = none := by simpa [evStep] using clean
    have here : resolveAccesses d.widths d.context (d.after pre) p ++ valueRead d.widths d.context (d.after pre) p =
        left ++ sa :: right := whole
    rcases valueRead_cases d.widths d.context (d.after pre) p with none_ | one
    · rw [none_] at here
      exact form (named p (by simp [Ev.places])) (FirstEvent.access ok) (no_part ok) here (by simp)
    · rw [one] at here
      exact read (by simp [Ev.places]) ok here (by simp)
  | test p v => exact read (by simp [Ev.places]) (by simpa [evStep] using clean) whole (by simp)
  | branch p => exact read (by simp [Ev.places]) (by simpa [evStep] using clean) whole (by simp)
  | handle x p => exact read (by simp [Ev.places]) (by simpa [evStep] using clean) whole (by simp)
  | atomicBegin x p g =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    exact read (by simp [Ev.places]) (by simpa using clean.1) whole (whole_one x)
  | formRef r p =>
    have ok : formationRejection d.context (d.after pre) p = none := by
      simp only [evStep, Kernel.formRef] at clean
      split at clean
      · simp at clean
      · assumption
    exact form (named p (by simp [Ev.places])) (FirstEvent.formation ok) (RowPrefixReferencesProof.formation_checks ok).1
      whole (whole_one r)
  | selectRef p v bs =>
    have ok : accessRejection d.context (d.after pre) p = none := by
      simp only [evStep] at clean
      split at clean
      · simp at clean
      · assumption
    exact form (named p (by simp [Ev.places])) (FirstEvent.access ok) (no_part ok) whole (whole_map (fun x => x.1) bs)
  | formEntries r m keys i =>
    simp only [evStep] at clean
    split at clean
    · rename_i okm okk
      simp only [accs, evAccesses, List.append_assoc] at whole
      rcases resolve_split I (FirstEvent.formation okm) (RowPrefixReferencesProof.formation_checks okm).1
        (named m (by simp [Ev.places])) (l₀ := []) rfl (by simp) whole eq count H with go | ⟨l, before, rest⟩
      · exact go
      rcases take_split I (FirstEvent.formation okk) (RowPrefixReferencesProof.formation_checks okk).1
        (named keys (by simp [Ev.places])) (by simp) before (fun s hs => resolveAccesses_read hs) rest eq count H with
        go | ⟨l, _, rest⟩
      · exact go
      · exact writes_go H rest (whole_one r)
    · simp at clean
    · simp at clean
  | formRange r b lo hi =>
    simp only [accs, evAccesses] at whole
    cases ht : d.context.body.placeTy d.context.tc b with
    | none => simp [ht] at whole
    | some t =>
      simp only [ht] at whole
      have ok : formationRejection d.context (d.after pre) (b.extend [.range t lo hi]) = none := by
        simp only [evStep, Kernel.formRange, ht, Kernel.formRef] at clean
        split at clean
        · simp at clean
        · assumption
      have n := named b (by simp [Ev.places])
      have shape : stepsTyped d.context.tc d.context.body (b.extend [.range t lo hi]) = true := by
        have typed := I.typed.1
        have ht : d.b.placeTy d.R.tc b = some t := ht
        simp only [evTyped, ht] at typed
        split at typed
        · rename_i t' tb _ eq
          obtain rfl := Option.some.inj eq
          exact (Bool.and_eq_true_iff.mp typed).1
        · cases typed
      refine form ⟨no_deref shape, n.root, fun s hs i hi' => ?_,
        fun i hi => n.keyed i ((List.mem_append.mp hi).resolve_right (by simp))⟩ (FirstEvent.formation ok)
        (RowPrefixReferencesProof.formation_checks ok).1 whole (whole_one r)
      rcases List.mem_append.mp hs with hs | hs
      · exact n.syms s hs i hi'
      · rw [List.mem_singleton.mp hs] at hi'
        exact (RowPart.named_at I.named I.split).2 i (List.mem_append_right _ hi')
  | decide h claim =>
    have ok : accessRejection d.context (d.after pre) h = none := by simpa [evStep] using clean
    rcases take_split I (FirstEvent.access ok) (no_part ok) (named h (by simp [Ev.places])) (l₀ := []) (by simp) rfl
      (by simp) whole eq count H with go | ⟨l, before, rest⟩
    · exact go
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at rest
      obtain ⟨rfl, _⟩ := rest
      have quiet : ∀ s ∈ left, s.kind = .read := by
        intro s hs
        rw [before] at hs
        rcases List.mem_append.mp hs with hs | hs
        · exact resolveAccesses_read hs
        · rw [List.mem_singleton.mp hs]
      have first := Guards.decide_first (Guards.atomicsFormed_of_form d.reached.1.2.1 d.body) d.atNode I.split
      exact H.words _ _ _ rfl fun R => (reads_roots I eq count quiet R).trans (by rw [entry_store I first])
    | cons x l => simp at rest
  | transfer f n => exact absurd rfl (List.any_eq_false.mp I.ordinary _ I.mem)
  | storeRef | scopeExit | join | joinOne | input | atomicEnd => exact absurd whole (by simp [accs, evAccesses])

end EventCut
end Kernel
