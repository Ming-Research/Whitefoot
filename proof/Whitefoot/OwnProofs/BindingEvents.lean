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

/-- `Q` holds of a cut before the access `sa` of the event, after its accesses
`left`: where `sa` writes a whole binding, where it is an operand's, and where
it is of a place judged after reads alone, a read of the place's resolution or
the access of the place itself. -/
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
  | start f args x =>
    rcases leaves_split I args (fun _ _ => []) (fun _ _ => (List.append_nil _).symm) clean
      (fun p m mem => source_place mem) eq H with go | ⟨l, _, rest⟩
    · exact go
    · exact writes_go H rest (by simp)
  | ret ss r =>
    have ok : (useLeaves d.context (d.after pre) (ss.flatMap Src.leaves)).2 = [] := by
      cases r with
      | none => exact clean
      | some r => simp [evStep] at clean
    rcases leaves_split I (ss.flatMap Src.leaves) (fun _ _ => []) (fun _ _ => (List.append_nil _).symm) ok
      (fun p m mem => by
        obtain ⟨s, hs, inside⟩ := List.mem_flatMap.mp mem
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs, source_place inside⟩)) eq H with
      go | ⟨l, _, rest⟩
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
    have ok : ∀ y ∈ g.named x p, accessRejection d.context (d.after pre) y.2 = none := fun y hy =>
      List.filterMap_eq_nil_iff.mp clean.1 y hy
    -- the handles are read one after another
    have handles : ∀ (ys : List (String × RPlace Ty)), (∀ y ∈ ys, y ∈ g.named x p) →
        ∀ {l₀ l₁ tail : List (SAccess Ty)}, left = l₀ ++ l₁ → (∀ s ∈ l₀, s.kind = .read) →
        (ys.flatMap fun y => resolveAccesses d.widths d.context (d.after pre) y.2 ++
          [⟨.read, resolve (d.after pre) y.2, false, some y.2, none⟩]) ++ tail = l₁ ++ sa :: right →
        Q ∨ ∃ l, tail = l ++ sa :: right := by
      intro ys
      induction ys with
      | nil => exact fun _ _ _ _ _ _ here => .inr ⟨_, here⟩
      | cons y ys ih =>
        intro mem l₀ l₁ tail before reads here
        have inside := mem y List.mem_cons_self
        rw [List.flatMap_cons, List.append_assoc, List.append_assoc, List.singleton_append] at here
        rcases take_split I (FirstEvent.access (ok y inside)) (no_part (ok y inside))
          (named y.2 (List.mem_map.mpr ⟨y, inside, rfl⟩)) (by simp) before reads here eq count H
          with go | ⟨l, eq₁, rest⟩
        · exact .inl go
        · refine ih (fun z hz => mem z (List.mem_cons_of_mem _ hz)) (l₀ := l₀ ++
            (resolveAccesses d.widths d.context (d.after pre) y.2 ++
              [⟨.read, resolve (d.after pre) y.2, false, some y.2, none⟩])) (l₁ := l) ?_ ?_ rest
          · rw [before, eq₁]
            simp
          · intro s hs
            rcases List.mem_append.mp hs with hs | hs
            · exact reads s hs
            · rcases List.mem_append.mp hs with hs | hs
              · exact resolveAccesses_read hs
              · rw [List.mem_singleton.mp hs]
    rcases handles _ (fun _ h => h) (l₀ := []) rfl (by simp) whole with go | ⟨l, rest⟩
    · exact go
    · exact writes_go H rest (whole_map (fun y : String × RPlace Ty => y.1) (g.named x p))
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
      refine form ⟨no_deref shape, n.root, ?_, ?_⟩ (FirstEvent.formation ok) (RowPrefixReferencesProof.formation_checks ok).1 whole
        (whole_one r)
      · intro s hs i hi'
        rcases List.mem_append.mp hs with hs | hs
        · exact n.syms s hs i hi'
        · rw [List.mem_singleton.mp hs] at hi'
          exact (RowPart.named_at I.named I.split).2 i (List.mem_append_right _ hi')
      · intro i hi'
        rcases List.mem_append.mp hi' with hi' | hi'
        · exact n.keyed i hi'
        · cases List.mem_singleton.mp hi'
  | transfer f n => exact absurd rfl (List.any_eq_false.mp I.ordinary _ I.mem)
  | storeRef | scopeExit | join | joinOne | input | atomicEnd => exact absurd whole (by simp [accs, evAccesses])

end EventCut
end Kernel
