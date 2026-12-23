import Whitefoot.OwnProofs.Common

/-!
# The store an execution starts with

The start's store is the caller's with the arguments bound as a call binds
them (`StartState.store_eq`), and its trace ends with the records of those
bindings (`StartState.trace_eq`). A reference it holds is an argument, which
reaches the caller's bindings, named constants and frozen objects only
(`EntryStart.admits`), so no object's state and nothing of the entry's own
activation.
-/

namespace Kernel

theorem bound_name_cases {Ty : Type} {b : Body Ty} {x : String} (hx : x ∈ b.boundNames) :
    (∃ t, (x, t, BindMode.own) ∈ b.params) ∨
      ∃ y t, (y, t, BindMode.ref) ∈ b.params ∧ (x = y ∨ x = entryName y) := by
  rcases List.mem_append.mp hx with hp | hs
  · obtain ⟨⟨y, t, mode⟩, hm, rfl⟩ := List.mem_map.mp hp
    cases mode with
    | own => exact .inl ⟨t, hm⟩
    | ref => exact .inr ⟨y, t, hm, .inl rfl⟩
  · obtain ⟨⟨y, t, mode⟩, hm, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hp, hm⟩ := List.mem_filter.mp hm
    have he : mode = .ref := beq_iff_eq.mp hm
    subst mode
    exact .inr ⟨y, t, hp, .inr rfl⟩

namespace StartState

variable {C P Ty : Type} [Code C P]

/-- The start's store before the arguments are bound. -/
def before (c : C) : Store where
  roots := (Code.entryStart c).caller.map (fun x => (Root.binding ([], 0) x.1, Held.owned x.2)) ++
    ((Code.entryStart c).objects.zipIdx.map (fun x => (x.1.kind.root ([], x.2), Held.owned x.1.value)) ++
      (Code.consts c).map (fun x => (.constant x.1, .owned x.2)))
  acts := if (Code.entryStart c).caller.isEmpty then [] else [([], 0)]

private theorem bind_fresh (act : ActId) : ∀ (args : List (String × Held)) (s : Store),
    (args.map (·.1)).Nodup → (∀ x v, x ∈ args.map (·.1) → (Root.binding act x, v) ∉ s.roots) →
    args.foldl (fun s (x : String × Held) => s.setRoot (.binding act x.1) (some x.2)) s =
      { s with roots := args.reverse.map (fun x => (Root.binding act x.1, x.2)) ++ s.roots }
  | [], _, _, _ => rfl
  | (x, v) :: args, s, nd, fresh => by
    rw [List.map_cons, List.nodup_cons] at nd
    have kept : s.roots.filter (·.1 != Root.binding act x) = s.roots := by
      rw [List.filter_eq_self]
      rintro ⟨r, w⟩ mem
      rw [bne_iff_ne]
      intro eq
      have eq : r = .binding act x := eq
      subst eq
      exact fresh x w List.mem_cons_self mem
    have set : s.setRoot (.binding act x) (some v) = { s with roots := (.binding act x, v) :: s.roots } := by
      simp only [Store.setRoot, kept]
    rw [List.foldl_cons]
    show args.foldl _ (s.setRoot (.binding act x) (some v)) = _
    rw [set, bind_fresh act args _ nd.2]
    · simp
    · intro y w hy mem
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
        exact nd.1 hy
      · exact fresh y w (List.mem_cons_of_mem _ hy) mem

/-- No root of the store before the arguments are bound is of the entry's
activation. -/
theorem before_fresh (c : C) (x : String) (v : Held) :
    (Root.binding (Code.entryStart (P := P) c).act x, v) ∉ (before (P := P) c).roots := by
  intro mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
    have one := EntryStart.act_of_caller (List.mem_map.mpr ⟨y, hy, rfl⟩)
    have same := (Root.binding.inj (Prod.mk.inj eq).1).1
    rw [one] at same
    simp at same
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨y, _, eq⟩ := List.mem_map.mp mem
    exact ObjKind.root_ne_binding _ _ _ _ (Prod.mk.inj eq).1
  · obtain ⟨y, _, eq⟩ := List.mem_map.mp mem
    cases (Prod.mk.inj eq).1

theorem before_unborn (c : C) : (Code.entryStart (P := P) c).act ∉ (before (P := P) c).acts := by
  unfold before EntryStart.act
  cases (Code.entryStart (P := P) c).caller.isEmpty <;> simp

/-- The start's store is the caller's with the arguments bound, as a call
binds them. -/
theorem store_eq (c : C) (record : Bool := true) :
    (Machine.start c record : Machine P).store =
      bindArgs (before (P := P) c) (Code.entryStart (P := P) c).act (Code.entryStart (P := P) c).args := by
  have bound := bind_fresh (Code.entryStart (P := P) c).act (Code.entryStart (P := P) c).args
    ((before (P := P) c).beginActivation (Code.entryStart (P := P) c).act) (Code.entryStart_formed (P := P) c).args
    (fun x v _ => before_fresh c x v)
  refine Eq.trans ?_ bound.symm
  show (⟨(Code.entryStart (P := P) c).roots ++ _, (Code.entryStart (P := P) c).acts⟩ : Store) = _
  unfold EntryStart.roots EntryStart.acts EntryStart.act before Store.beginActivation
  cases (Code.entryStart (P := P) c).caller.isEmpty <;> simp

/-- The start with the trace of the preparation alone. -/
def prepared (c : C) : Machine P :=
  { (Machine.start c : Machine P) with
    trace := (((Code.entryStart (P := P) c).objects.zipIdx.flatMap (fun x =>
      .create ([], x.2) :: List.replicate (x.1.handles - 1) (.share ([], x.2)))).map
        fun k => ({ strand := [], kind := k, origin := [] } : Event)).toArray }

/-- The start's trace ends with the records a call makes of the arguments it
binds. -/
theorem trace_eq (c : C) :
    (Machine.start c : Machine P).trace = ((prepared c : Machine P).emit []
      (bindEvents (Code.entryStart (P := P) c).act (Code.entryStart (P := P) c).args)).trace := by
  have origin : (prepared c : Machine P).originOf [] = [] := by
    simp [prepared, Machine.originOf, Machine.strand?, Machine.start, Machine.startAt, Strand.origin]
  have record : (prepared c : Machine P).record = true := rfl
  rw [Machine.emit, if_pos record]
  show ((startEvents (Code.entryStart c)).map _).toArray = _
  simp only [origin, startEvents, List.map_append, prepared]
  simp
  intro _ _
  exact origin

/-- A place an argument selects or depends on lies outside the entry's
activation. -/
theorem outside (c : C) {x : String} {v : Held} (arg : (x, v) ∈ (Code.entryStart (P := P) c).args) {q : Place}
    (hq : q ∈ v.targets.getD [] ∨ q ∈ v.support.places) (y : String) :
    q.root ≠ .binding (Code.entryStart (P := P) c).act y := by
  intro eq
  obtain ⟨zero, mem⟩ := EntryStart.admits_binding ((Code.entryStart_formed (P := P) c).refs _ arg q hq) eq
  rw [EntryStart.act_of_caller mem] at zero
  simp at zero

/-- A reference the start holds is an argument, and each place it selects or
depends on lies under a root a reference may reach. -/
theorem reference {c : C} {record : Bool} {a : ActId} {x : String} {held : Held} {ts : List Place}
    (get : (Machine.start c record : Machine P).store.root? (.binding a x) = some held)
    (ref : held.targets = some ts) :
    a = (Code.entryStart (P := P) c).act ∧ (x, held) ∈ (Code.entryStart (P := P) c).args ∧
      ∀ q : Place, q ∈ ts ∨ q ∈ held.support.places → (Code.entryStart (P := P) c).admits q.root := by
  have mem := EntryStart.mem_of_lookup get
  obtain ⟨y, root, arg⟩ := Machine.start_reference mem ref
  obtain ⟨rfl, rfl⟩ := Root.binding.inj root
  exact ⟨rfl, arg, fun _ hq => Machine.start_admits mem ref hq⟩

/-- No reference of the start selects or depends on a place of an object's
state. -/
theorem no_state {c : C} {record : Bool} {r : Root} {held : Held} {ts : List Place}
    (get : (Machine.start c record : Machine P).store.root? r = some held)
    (ref : held.targets = some ts) {q : Place} (hq : q ∈ ts ∨ q ∈ held.support.places) (o : ObjId) :
    q.root ≠ .state o := by
  intro eq
  have admits := Machine.start_admits (EntryStart.mem_of_lookup get) ref hq
  rw [eq] at admits
  exact admits

/-- The last record of a root at the start is an argument's. -/
theorem last_argument {c : C} {record : Bool} {r : Root} {k : Nat} {ts : List Place} {support : RefSupport}
    (last : lastBind (Machine.start c record : Machine P).trace r = some (k, ts, support)) :
    ∃ x v, r = .binding (Code.entryStart (P := P) c).act x ∧ (x, v) ∈ (Code.entryStart (P := P) c).args ∧
      v.targets = some ts ∧ v.support = support := by
  suffices found : ∀ (l : List Nat) (acc : Option (Nat × List Place × RefSupport)),
      (∀ i us b, acc = some (i, us, b) → ∃ e ∈ (Machine.start c record : Machine P).trace.toList,
        e.kind = .refBind r us b) →
      ∀ i us b, l.foldl (fun (acc : Option (Nat × List Place × RefSupport)) (i : Nat) =>
        match ((Machine.start c record : Machine P).trace[i]? : Option Event) with
        | some e =>
          match e.kind with
          | .refBind r' ts b => if r' == r then some (i, ts, b) else acc
          | _ => acc
        | none => acc) acc = some (i, us, b) →
      ∃ e ∈ (Machine.start c record : Machine P).trace.toList, e.kind = .refBind r us b by
    obtain ⟨e, mem, kind⟩ := found _ none (fun _ _ _ h => by cases h) k ts support last
    obtain ⟨_, _, _, ⟨_, _, _, h | h⟩ | ⟨x, v, us, arg, targets, h⟩⟩ := Machine.start_event mem
    · rw [kind] at h; cases h
    · rw [kind] at h; cases h
    · rw [kind] at h
      obtain ⟨rfl, rfl, rfl⟩ := EvKind.refBind.inj h
      exact ⟨x, v, rfl, arg, targets, rfl⟩
  intro l
  induction l with
  | nil => exact fun acc old => old
  | cons j l ih =>
    intro acc old
    rw [List.foldl_cons]
    refine ih _ ?_
    intro i us b eq
    split at eq
    · rename_i e at_j
      split at eq
      · rename_i r' ts' b' kind
        split at eq
        · rename_i same
          obtain rfl := beq_iff_eq.mp same
          obtain ⟨_, rest⟩ := Prod.mk.inj (Option.some.inj eq)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
          exact ⟨e, List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact at_j), kind⟩
        · exact old i us b eq
      · exact old i us b eq
    · exact old i us b eq

/-- An activation other than the entry's has no record at the start. -/
theorem unrecorded {c : C} {record : Bool} {a : ActId} (ne : a ≠ (Code.entryStart (P := P) c).act) (x : String) :
    lastBind (Machine.start c record : Machine P).trace (.binding a x) = none := by
  cases last : lastBind (Machine.start c record : Machine P).trace (.binding a x) with
  | none => rfl
  | some z =>
    obtain ⟨_, _, _⟩ := z
    obtain ⟨y, _, eq, _⟩ := last_argument last
    exact absurd (Root.binding.inj eq).1 ne

/-- Before the arguments are bound no root holds a reference. -/
theorem before_plain {c : C} {r : Root} {held : Held} (mem : (r, held) ∈ (before (P := P) c).roots) :
    held.targets = none := by
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
    cases eq
    rfl
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
    cases eq
    rfl
  · obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
    cases eq
    rfl

/-- Binding the arguments keeps every root. -/
theorem before_kept {c : C} {record : Bool} {r : Root} {held : Held}
    (mem : (r, held) ∈ (before (P := P) c).roots) :
    (r, held) ∈ (Machine.start c record : Machine P).store.roots := by
  rcases List.mem_append.mp mem with mem | mem
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ mem))
  rcases List.mem_append.mp mem with mem | mem
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ mem))
  · exact List.mem_append_right _ mem

/-- The entry's frame. -/
abbrev frame (c : C) : Frame P := { point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }

/-- The entry's frame runs its row at the start. -/
theorem running (R : Realized C P Ty) :
    RunningFrame R.code R.env (Machine.start R.code) [] { id := [], frames := [frame R.code] } (frame R.code) :=
  ⟨.refl _, rfl, rfl, rfl, rfl, [], rfl⟩

variable [DecidableEq Ty] {R : Realized C P Ty}

/-- What a realized run establishes of its entry's call. -/
theorem realized (h : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) :
    EntryRealized (P := P) R.code R.tc R.prog R.nodeOf := h.2.2.2.2.2.2.2.2.2.2.2.1

/-- The entry's function has a body with a first node. -/
theorem entry_body (h : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) :
    ∃ b, R.prog[0]? = some b ∧ 0 < b.nodes.length := by
  have point : R.nodeOf (Code.entry R.code) = some (0, 0) := h.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨fn, j, here, step⟩ := realizes_at h (running R)
  have same : (0, 0) = (fn, j) := Option.some.inj (point.symm.trans here)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  unfold stepRealizes stepRealizesAt at step
  split at step
  · cases step
  · rename_i c a node hat
    obtain ⟨b, hb, _, hnode, _⟩ := nodeAt?_some hat
    exact ⟨b, hb, (List.getElem?_eq_some_iff.mp hnode).1⟩

/-- The arguments carry the names a call of the entry's function binds. -/
theorem names (h : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) :
    (Code.entryStart (P := P) R.code).args.map Prod.fst = ((R.prog[0]?).map Body.boundNames).getD [] := by
  obtain ⟨b, body, _⟩ := entry_body h
  rw [body]
  exact ((realized h).args b body).names

/-- An argument that is a reference is bound to a reference parameter or to
its entry copy. -/
theorem reference_names (h : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) {b : Body Ty}
    (body : R.prog[0]? = some b) {x : String} {held : Held}
    (arg : (x, held) ∈ (Code.entryStart (P := P) R.code).args) (ref : held.targets.isSome = true) :
    ∃ y t, (y, t, BindMode.ref) ∈ b.params ∧ (x = y ∨ x = entryName y) := by
  have args := (realized h).args b body
  have bound : x ∈ b.boundNames := by
    rw [← args.names]
    exact List.mem_map_of_mem arg
  rcases bound_name_cases bound with ⟨t, own⟩ | found
  · obtain ⟨v, mem, _⟩ := args.values.owned x t own
    have nd := (Code.entryStart_formed (P := P) R.code).args
    have one := EntryStart.lookup_of_mem nd arg
    have two := EntryStart.lookup_of_mem nd mem
    rw [one] at two
    cases two
    cases ref
  · exact found

end StartState

end Kernel
