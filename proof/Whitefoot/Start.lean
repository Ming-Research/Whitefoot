module

public import Whitefoot.Store

/-!
# What the entry receives (PROG-3)

An execution starts by an ordinary call of the entry, whose arguments the
implementation prepares as a caller does. `EntryStart` holds what that call
brings: the arguments, the storage of the caller they reach and the objects
their handles name. `Machine.start` binds them.
-/

@[expose] public section


namespace Kernel

/-- The handles of objects a held value is or holds. -/
def Held.handleList : Held → List ObjId
  | .owned v => v.handles
  | _ => []

/-- An object that exists before the entry starts: its kind, the number of
its handles, its state or value, and the walk of that value [STOR-3]. -/
structure StartObject where
  kind : ObjKind
  handles : Nat
  value : Owned
  walk : Owned → List ObjId

/-- What the call of the entry brings to an execution [PROG-3]: the value of
each argument, by its parameter's name; bindings of the entry's caller, those
a reference argument reaches and those in which the caller keeps a handle of
an object of the start; and the objects the handles in them name. A binding
that keeps a handle may be one no argument reaches: a reference into a frozen
object is valid only while such a handle is left [REF-2] (`FrozenKept`).
The `i`-th object is the `i`-th the root context created, `([], i)`. -/
structure EntryStart where
  args : List (String × Held) := []
  caller : List (String × Owned) := []
  objects : List StartObject := []

namespace EntryStart

variable {s : EntryStart}

/-- The activation of the entry. Where arguments reach storage of the
entry's caller, that storage belongs to activation 0 and the entry runs in
the next one, as a callee does; otherwise the entry runs in activation 0. A
reference so selects only an older activation's bindings. The number is not
observable [EXEC-7]. -/
def act (s : EntryStart) : ActId := ([], if s.caller.isEmpty then 0 else 1)

/-- The activations that exist at the start: the entry's and its caller's. -/
def acts (s : EntryStart) : List ActId :=
  if s.caller.isEmpty then [([], 0)] else [([], 1), ([], 0)]

/-- What the roots of the start hold beside the named constants, the last
bound argument first, as a call leaves them. -/
def roots (s : EntryStart) : List (Root × Held) :=
  s.args.reverse.map (fun x => (Root.binding s.act x.1, x.2)) ++
    (s.caller.map (fun x => (Root.binding ([], 0) x.1, Held.owned x.2)) ++
      s.objects.zipIdx.map (fun x => (x.1.kind.root ([], x.2), Held.owned x.1.value)))

/-- The handles the arguments, the caller's bindings and the objects hold. -/
def handles (s : EntryStart) : List ObjId :=
  s.args.flatMap (·.2.handleList) ++
    (s.caller.flatMap (·.2.handles) ++ s.objects.flatMap (·.value.handles))

/-- The roots a reference argument may reach: a binding of the entry's
caller, a named constant or a frozen object's value. A shared object's state
is reached only within an atomic statement [EXEC-2, SHARE-2], and no
reference reaches a word [SHARE-3]. -/
def admits (s : EntryStart) : Root → Prop
  | .binding a x => a = ([], 0) ∧ x ∈ s.caller.map (·.1)
  | .constant _ => True
  | .frozen o => ∃ i x, o = ([], i) ∧ s.objects[i]? = some x ∧ x.kind = .frozen
  | _ => False

/-- What every caller establishes of what it passes, apart from types
[PROG-3]: no name is given twice; each place a reference argument selects or
depends on lies under a root a reference may reach; every handle names an
object of the start; and each object counts its handles, at least one, since
a creation gives one and the end of the last is followed by the object's end
of life [EXEC-2]. -/
structure Formed (s : EntryStart) : Prop where
  args : (s.args.map (·.1)).Nodup
  caller : (s.caller.map (·.1)).Nodup
  refs : ∀ a ∈ s.args, ∀ p : Place, p ∈ a.2.targets.getD [] ∨ p ∈ a.2.support.places → s.admits p.root
  known : ∀ o ∈ s.handles, ∃ i, o = ([], i) ∧ i < s.objects.length
  counted : ∀ (i : Nat) (x : StartObject), s.objects[i]? = some x →
    x.handles = s.handles.count ([], i) ∧ 0 < x.handles

/-- An entry that receives nothing. -/
theorem formed_empty : ({} : EntryStart).Formed where
  args := List.nodup_nil
  caller := List.nodup_nil
  refs := fun _ h => by cases h
  known := fun _ h => by cases h
  counted := fun _ _ h => by simp at h

theorem act_fst (s : EntryStart) : s.act.1 = [] := rfl

theorem act_mem (s : EntryStart) : s.act ∈ s.acts := by
  unfold act acts
  cases s.caller.isEmpty <;> simp

/-- Each activation of the start is the root context's, no newer than the
entry's. -/
theorem of_mem_acts {a : ActId} (h : a ∈ s.acts) : a.1 = [] ∧ a.2 ≤ s.act.2 := by
  unfold acts at h
  unfold act
  cases e : s.caller.isEmpty <;> rw [e] at h <;> simp at h ⊢
  · rcases h with rfl | rfl <;> simp
  · subst h
    simp

theorem nodup_acts (s : EntryStart) : s.acts.Nodup := by
  unfold acts
  cases s.caller.isEmpty <;> simp

/-- Where the caller has a binding, the entry runs in the activation after
the caller's. -/
theorem act_of_caller {x : String} (h : x ∈ s.caller.map (·.1)) : s.act = ([], 1) := by
  unfold act
  cases e : s.caller with
  | nil => rw [e] at h; simp at h
  | cons => rfl

theorem caller_mem_acts {x : String} (_ : x ∈ s.caller.map (·.1)) : (([], 0) : ActId) ∈ s.acts := by
  unfold acts
  cases s.caller.isEmpty <;> simp

/-- What a root of the start holds, by the part of the start that gives it. -/
inductive Holds (s : EntryStart) : Root → Held → Prop where
  | arg {x : String} {h : Held} : (x, h) ∈ s.args → Holds s (.binding s.act x) h
  | caller {x : String} {v : Owned} : (x, v) ∈ s.caller → Holds s (.binding ([], 0) x) (.owned v)
  | object {i : Nat} {x : StartObject} : s.objects[i]? = some x →
      Holds s (x.kind.root ([], i)) (.owned x.value)

theorem holds_of_mem {r : Root} {h : Held} (mem : (r, h) ∈ s.roots) : s.Holds r h := by
  unfold roots at mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨⟨x, v⟩, hx, e⟩ := List.mem_map.mp mem
    cases e
    exact .arg (List.mem_reverse.mp hx)
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨⟨x, v⟩, hx, e⟩ := List.mem_map.mp mem
    cases e
    exact .caller hx
  · obtain ⟨⟨x, i⟩, hx, e⟩ := List.mem_map.mp mem
    cases e
    exact .object (List.mk_mem_zipIdx_iff_getElem?.mp hx)

theorem mem_of_holds {r : Root} {h : Held} (held : s.Holds r h) : (r, h) ∈ s.roots := by
  unfold roots
  cases held with
  | arg hx => exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_reverse.mpr hx, rfl⟩)
  | caller hx =>
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hx, rfl⟩))
  | object hx =>
    exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_, List.mk_mem_zipIdx_iff_getElem?.mpr hx, rfl⟩))

/-- An object's root names the object. -/
theorem _root_.Kernel.ObjKind.root_inj {k l : ObjKind} {o p : ObjId} (h : k.root o = l.root p) :
    k = l ∧ o = p := by
  cases k <;> cases l <;> simp [ObjKind.root] at h <;> exact ⟨rfl, h⟩

theorem _root_.Kernel.ObjKind.root_ne_binding (k : ObjKind) (o : ObjId) (a : ActId) (x : String) :
    k.root o ≠ .binding a x := by
  cases k <;> simp [ObjKind.root]

theorem _root_.Kernel.ObjKind.root_ne_constant (k : ObjKind) (o : ObjId) (x : String) :
    k.root o ≠ .constant x := by
  cases k <;> simp [ObjKind.root]

/-- The handles a root of the start holds are among the start's. -/
theorem Holds.handles_mem {r : Root} {h : Held} (held : s.Holds r h) {o : ObjId} (has : o ∈ h.handleList) :
    o ∈ s.handles := by
  unfold handles
  cases held with
  | arg hx => exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hx, has⟩)
  | caller hx => exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hx, has⟩))
  | object get =>
    exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? get, has⟩))

/-- No root of the start is a named constant's. -/
theorem Holds.ne_constant {r : Root} {h : Held} (held : s.Holds r h) (x : String) : r ≠ .constant x := by
  cases held with
  | arg => simp
  | caller => simp
  | object => exact ObjKind.root_ne_constant _ _ _

/-- A binding of the start is an argument's or the caller's. -/
theorem Holds.binding {r : Root} {h : Held} (held : s.Holds r h) {a : ActId} {x : String}
    (e : r = .binding a x) :
    (a = s.act ∧ (x, h) ∈ s.args) ∨ (a = ([], 0) ∧ ∃ v, h = .owned v ∧ (x, v) ∈ s.caller) := by
  cases held with
  | arg hx => cases e; exact .inl ⟨rfl, hx⟩
  | caller hx => cases e; exact .inr ⟨rfl, _, rfl, hx⟩
  | object => exact absurd e (ObjKind.root_ne_binding _ _ _ _)

/-- An object's root holds the object's value at the start. -/
theorem Holds.objectRoot {r : Root} {h : Held} (held : s.Holds r h) {k : ObjKind} {o : ObjId}
    (e : r = k.root o) : ∃ i x, o = ([], i) ∧ s.objects[i]? = some x ∧ x.kind = k ∧ h = .owned x.value := by
  cases held with
  | arg => exact absurd e.symm (ObjKind.root_ne_binding _ _ _ _)
  | caller => exact absurd e.symm (ObjKind.root_ne_binding _ _ _ _)
  | object hx =>
    obtain ⟨kind, eq⟩ := ObjKind.root_inj e
    exact ⟨_, _, eq.symm, hx, kind, rfl⟩

/-- The activation of a binding of the start exists. -/
theorem Holds.act_mem {r : Root} {h : Held} (held : s.Holds r h) {a : ActId} {x : String}
    (e : r = .binding a x) : a ∈ s.acts := by
  rcases held.binding e with ⟨rfl, _⟩ | ⟨rfl, v, _, hx⟩
  · exact EntryStart.act_mem s
  · exact caller_mem_acts (List.mem_map.mpr ⟨_, hx, rfl⟩)

/-- A reference argument reaches no binding but the caller's. -/
theorem admits_binding {r : Root} (h : s.admits r) {a : ActId} {x : String} (e : r = .binding a x) :
    a = ([], 0) ∧ x ∈ s.caller.map (·.1) := by
  subst e
  exact h

/-- A reference the start holds is an argument's, in the entry's activation. -/
theorem Holds.reference {r : Root} {h : Held} (held : s.Holds r h) {ts : List Place}
    (ref : h.targets = some ts) : ∃ x, r = .binding s.act x ∧ (x, h) ∈ s.args := by
  cases held with
  | arg hx => exact ⟨_, rfl, hx⟩
  | caller => cases ref
  | object => cases ref

/-- The roots of the start are distinct. -/
theorem Formed.nodup_roots (f : s.Formed) : (s.roots.map (·.1)).Nodup := by
  have own : ∀ {α : Type} (a : ActId) (l : List (String × α)), (l.map (·.1)).Nodup →
      (l.map (fun x => Root.binding a x.1)).Nodup := by
    intro α a l nd
    unfold List.Nodup at nd ⊢
    rw [List.pairwise_map] at nd ⊢
    exact nd.imp fun h e => h (Root.binding.inj e).2
  have objs : (s.objects.zipIdx.map (fun x => x.1.kind.root ([], x.2))).Nodup := by
    have nd : (s.objects.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range'
    unfold List.Nodup at nd ⊢
    rw [List.pairwise_map] at nd ⊢
    exact nd.imp fun h e => h (Prod.mk.inj (ObjKind.root_inj e).2).2
  have args : (s.args.reverse.map (·.1)).Nodup := by
    rw [List.map_reverse]
    exact List.pairwise_reverse.mpr (f.args.imp fun h => Ne.symm h)
  unfold roots
  simp only [List.map_append, List.map_map, Function.comp_def]
  refine List.nodup_append.mpr ⟨own _ _ args, List.nodup_append.mpr ⟨own _ _ f.caller, objs, ?_⟩, ?_⟩
  · intro a ha b hb e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact ObjKind.root_ne_binding _ _ _ _ e.symm
  · intro a ha b hb e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have one := act_of_caller (List.mem_map.mpr ⟨y, hy, rfl⟩)
      have same := (Root.binding.inj e).1
      rw [one] at same
      simp at same
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      exact ObjKind.root_ne_binding _ _ _ _ e.symm

/-- What a list of distinct keys gives at a key it holds. -/
theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {l : List (α × β)}, (l.map (·.1)).Nodup → (k, v) ∈ l → (l.find? (·.1 == k)).map (·.2) = some v
  | [], _, h => by cases h
  | x :: l, nd, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp h with e | h
    · subst e
      simp
    · have ne : (x.1 == k) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact nd.1 (List.mem_map.mpr ⟨(k, v), h, e.symm⟩)
      rw [List.find?_cons, ne]
      exact lookup_of_mem nd.2 h

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} {l : List (α × β)}
    (h : (l.find? (·.1 == k)).map (·.2) = some v) : (k, v) ∈ l := by
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp h
  have key : x.1 = k := beq_iff_eq.mp (List.find?_some (p := fun y : α × β => y.1 == k) hx)
  have mem := List.mem_of_find?_eq_some hx
  rw [← key, ← e]
  exact mem

end EntryStart

end Kernel
